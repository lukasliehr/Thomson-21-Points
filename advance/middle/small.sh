#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cp ../../spectral/tri.c ../degrees/small.c
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../small.c -o small ../degrees/plantri58/plantri.c
./small -c4g 21 > small.g6
python3 split.py
../degrees/agree ../degrees/cube20.bin base.g6 low0.g6 3 35
python3 -u low.py
