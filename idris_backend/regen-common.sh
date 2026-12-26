# Shared by the scripts that regenerate test inputs, which source it with
# ROOT set: builds the backend and translates one example.

BACKEND=${BACKEND:-"$ROOT/idris_backend/named_ir_dump"}
TOOL="$BACKEND/build/exec/idris2-named-ir"

STAGE=$(mktemp -d)
trap 'rm -rf "$STAGE"' EXIT

# Builds the tool if it is missing or older than one of its sources, whose output it would
# not give (pack relinks it at every call, a minute). pack supplies the pinned compiler and
# its `idris2` API library.
build_backend() {
  if [ ! -x "$TOOL" ] ||
     [ -n "$(find "$BACKEND/src" "$BACKEND/named-ir-dump.ipkg" -type f -newer "$TOOL")" ]; then
    (cd "$BACKEND" && pack --no-prompt build named-ir-dump.ipkg)
  fi
}

# translate SRC BUILD OUT EXAMPLE NAME [CODEGEN OPTIONS]: SRC/EXAMPLE.idr to OUT/NAME.lbs.
# On an error OUT/NAME.lbs stays as it was. Idris can exit 0 after an error and still
# write a file (a program that calls an undefined main), so its messages are read too.
translate() {
  src=$1; build=$2; out=$3; example=$4; name=$5
  shift 5
  rm -f "$STAGE/$name.lbs"
  status=0
  "$TOOL" --cg lambda-base "$@" --source-dir "$src" --build-dir "$build" \
    --output-dir "$STAGE" "$src/$example.idr" -o "$name.lbs" > "$STAGE/log" 2>&1 || status=$?
  cat "$STAGE/log" >&2
  if [ "$status" -ne 0 ] || grep -q '^Error' "$STAGE/log" || [ ! -s "$STAGE/$name.lbs" ]; then
    echo "failed: $name (the error is above); $out/$name.lbs is unchanged" >&2
    exit 1
  fi
  mkdir -p "$out"
  mv "$STAGE/$name.lbs" "$out/$name.lbs"
  echo "wrote $out/$name.lbs"
}
