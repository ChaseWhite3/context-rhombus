#!/bin/sh
# Regenerates Cat.v from the model, then checks both files.
#   ./build.sh            (needs racket and rocq on the PATH)
set -e
cd "$(dirname "$0")"
racket export.rhm
for f in Cat Basic Defined Identity; do
  rocq compile -Q . CA "$f.v"
done
echo "all four files check"
