#!/bin/sh
# Regenerates Stlc.v and Families.v from the model, then checks every file.
#   ./build.sh            (needs racket and rocq on the PATH)
set -e
cd "$(dirname "$0")"
racket export.rhm
for f in Relations Stlc Families Metatheory Soundness; do
  rocq compile -Q . AM "$f.v"
done
echo "all five files check"
