#!/bin/sh
# Regenerates the .lbs inputs of tests/roundtrip_idris_lambdabase,
# tests/roundtrip_idris_fixedwidth and tests/roundtrip_idris_fixedwidth_exact
# from the Idris examples, with the lambda-base codegen of named_ir_dump. Run
# from anywhere; builds the backend first if it is missing or out of date. Re-record `expected` afterwards if the output changes
# (cd tests/roundtrip_idris_lambdabase && sh run <binary>).
# TESTS names the directory the pools lie in (default: tests beside idris_backend).

set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
TESTS=${TESTS:-"$ROOT/tests"}
OUT="$TESTS/roundtrip_idris_lambdabase"
. "$ROOT/idris_backend/regen-common.sh"
build_backend

# gen EXAMPLE[:NAME] [CODEGEN OPTIONS]: EXAMPLE.idr to NAME.lbs (default EXAMPLE.lbs)
gen() {
  example=${1%%:*}
  name=${1#*:}
  shift
  translate "$ROOT/idris_backend/examples" "$BACKEND/build/idris" "$OUT" "$example" "$name" "$@"
}

for example in OnePlusOne LambdaBaseDemo Fibs Interp Label Matrix StdioOrder StdioEcho StdioRoutes StdioUnsafe StdioRuntime StdioDefault StdioStderr StdioChars FileOps \
    StdinNumbers Traced LineStats WordFreq DictSum DictSort DictSpec DictFoldM DictDot DictNested RecordOps StringCasts DoubleNeg DivMod DivZero; do
  gen "$example"
done

# Integer and Nat past 2^63: the exact Integer of the codegen
gen BigInteger --directive integer=exact
# Integer as the 64-bit Int with every overflow an error
gen IntegerChecked --directive integer=checked
# casts of large Integers to Double
gen BigDouble --directive integer=exact

# the fixed-width integers, in a pool of their own
OUT="$TESTS/roundtrip_idris_fixedwidth"
gen FixedWidth
# the same program with the exact Integer: Chez's string again
OUT="$TESTS/roundtrip_idris_fixedwidth_exact"
gen FixedWidth:FixedWidthExact --directive integer=exact
