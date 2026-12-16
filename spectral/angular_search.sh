#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B experiment.py
for i in 0 1 2; do
  (for k in 6 7; do
    python3 -B joint.py "select${k}_$i.g6" gap44 12 135 > "joint${k}_$i.log"
  done) &
done
wait
python3 -B angles_exact.py export trial-gap44-*.npz
python3 -B angles_exact.py gap44 112 trial-gap44-*.json |tee exact-gap44.log
