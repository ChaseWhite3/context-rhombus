#!/bin/sh
# Regenerates Cat.v and Allegory.v, then checks the proofs.
#   ./build.sh                     (needs racket and rocq on the PATH)
#   ./build.sh --relation-algebra  (also checks the library adapters and diamond)
set -e
cd "$(dirname "$0")"
racket export.rhm
for f in Cat Basic Defined Identity Models Special Allegory; do
  rocq compile -Q . CA "$f.v"
done
if [ "${1:-}" = "--relation-algebra" ]; then
  rocq compile -Q . CA RelationAlgebraModel.v
  rocq compile -Q . CA AllegoryModel.v
  rocq compile -Q . CA OperationalDag.v
fi
echo "Rocq build passed"
