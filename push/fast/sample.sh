#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
workers=${WORKERS:-4}
# Run after prepare.sh. Rebuild sample files from the pinned input shards with generate.sh and split.py if desired.
if [ -e sample.tar.xz ];then tar xf sample.tar.xz; fi
for d in 7 8; do
    python3 -B mass.py --output "sample-job-$d" --workers "$workers" --chunk 64 --source "ten$d.g6" "$@"
    cmp "sample-job-$d/0000/1.g6" "tail$d.g6"
    cmp "sample-job-$d/0000/2.g6" "hard$d.g6"
    cmp "sample-job-$d/0000/3.g6" "deep$d.g6"
done
