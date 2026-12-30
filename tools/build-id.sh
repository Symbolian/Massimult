#!/bin/sh
# Which build a program is: the commit of a tree and its date, with `-dirty` when files
# differ from it; `unknown` where the tree is no git checkout.
#   build-id.sh DIR [TREE]      writes it as DIR/build-id, which a program reads (Lib.BuildId)
#   build-id.sh --print [TREE]  prints it
# TREE: default the directory this is called in. Called by the prebuild of the packages.
set -eu
if [ "$1" = --print ]; then dir=; else dir=$1; fi
tree=${2:-.}
id=unknown
if commit=$(git -C "$tree" describe --always --dirty --abbrev=7 2> /dev/null); then
  id="$commit $(git -C "$tree" log -1 --format=%cs)"
fi
if [ -z "$dir" ]; then echo "$id"; exit 0; fi
mkdir -p "$dir"
# written only when it changes
[ -f "$dir/build-id" ] && [ "$(cat "$dir/build-id")" = "$id" ] || echo "$id" > "$dir/build-id"
