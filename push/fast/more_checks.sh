#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
workers=${WORKERS:-4}
python3 -B tables.py 96 640
python3 -B boundary.py 96
cat deep7.g6 deep8.g6 > last.g6
TUNE='10=1 5=.020 3=.85 13=-1 9=19 7=.001 8=.0002 14=.000032' python3 -B fast.py last.g6 rerun.g6 0 96 "$workers" 36 12 950 1050 1300 1 1
cmp last-b.g6 rerun.g6
WORKERS="$workers" bash retry.sh
cmp enhanced/sharp-left.g6 final28.g6
