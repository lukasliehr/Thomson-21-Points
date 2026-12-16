#!/usr/bin/env bash
# Optional numerical search in a scratch copy. No files here are proof inputs.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1
CXX=${CXX:-g++}
(
 cd power
 "$CXX" -std=c++20 -O3 -march=native -ffast-math -shared -fPIC mine.cpp -o minelib.so
 export COUNT_WIDE=1
 for h in 0 1; do
   python3 -c "from search import *; run(Model(21,.44,.7915,12,'12:$h',L=20,st=6),'trial$h',22)"
   python3 export.py "trial$h.npz"
 done
)
(
 cd threepoint
 "$CXX" -std=c++20 -O3 -march=native -ffast-math -shared -fPIC slack.cpp -o slack.so
 export LEG=16
 for k in 020 035 050 080 110; do
   python3 improve.py 21 14 .7915 .44 ".$k" 0 14 "trial$k"
   case "$k" in
      020) shift=.00000034 ;;
      035) shift=.0000012 ;;
      050|080) shift=.0000019 ;;
      110) shift=.0000024 ;;
   esac
   python3 ../anchor/rounding.py "trial$k.json" "trial$k.rounded.json" "$shift"
 done
)
