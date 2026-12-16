#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -std=c++20 -O3 -DSCALAR -fPIC -shared verify.cpp -o check.so
python3 -u tables.py 96 640
python3 -u boundary.py 96
python3 -u extra.py 96
