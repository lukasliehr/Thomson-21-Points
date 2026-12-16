#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -std=c++20 -O3 counts/ref/bern.cpp -o bern
bash build.sh
python3 -B prepare.py 21 6 stable
g++ -std=c++20 -O3 -march=native -fPIC -shared face.cpp -o face.so
