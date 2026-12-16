#!/usr/bin/env bash
# Optional numerical diagnostics only. Use a scratch copy.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
CXX=${CXX:-g++}
(
 cd degrees
 "$CXX" -std=c++20 -O3 -march=native -shared -fPIC min.cpp -o min.so
 python3 fast.py 3 .440 .7915 9 10 22 1 1
 python3 polish.py fast-3--1-9-10.npz trial3440 9
 python3 ../valence/export.py trial3440.npz trial3440.json
)
for folder in counts crossings; do
 (
  cd "$folder"
  "$CXX" -std=c++20 -O3 -march=native -ffast-math -shared -fPIC mine.cpp -o minelib.so
  export COUNT_WIDE=1
  if [[ "$folder" = counts ]]; then modes=(H m v); else modes=(m2q Hq m3q); fi
  for mode in "${modes[@]}"; do
   python3 -c "from search import *; run(Model(21,.440,.7915,12,'$mode',L=20,st=6),'trial_$mode',23)"
   python3 export.py "trial_$mode.npz"
  done
 )
done
