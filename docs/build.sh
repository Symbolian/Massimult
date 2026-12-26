#!/bin/sh
# Builds the documents: build/docs/NAME.pdf of every Typst file under docs/. Needs typst.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/docs
for f in docs/*.typ docs/specs/*.typ; do
  typst compile "$f" "build/docs/$(basename "${f%.typ}").pdf"
done
