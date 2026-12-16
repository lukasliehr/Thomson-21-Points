#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B train.py .01 21 bins --bins 99 --a .44 --b .792 --K 10 --J 8 --r 27 --grid 28 --keep 470 --out rank44 > rank44.log &
python3 -B hist.py 21 bins --bins 5 --a .44 --b .792 --K 10 --J 8 --r 24 --grid 28 --keep 470 --out hist44 > hist44.log &
wait
python3 -B export_hist.py rank44.npz hist44.npz
