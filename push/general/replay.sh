#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
n=${WORKERS:-8}
test -f ../fast/enhanced/tab96-640.bin
cat ../batch/remaining.g6 ../fast/final28.g6 |cmp - e147.g6
bash build.sh
python3 tables.py 84 768
python3 boundary.py 84
TUNE='10=1 5=.01 3=.85 13=-1 9=19 7=.00085 8=.00018 14=.00006' python3 -B fast.py e147.g6 trial.g6 0 84 "$n" 140 70 920 1300 1600 1 1
cmp trial.g6 left147.g6
cd ../fast/enhanced
TUNE='10=1 5=.01 3=.6 13=-1 9=19 7=.00075 8=.00017 14=.000027' python3 -B fast.py ../../general/left147.g6 newtail.g6 0 96 "$n" 36 12 1350 2500 4200 1 1
cmp newtail.g6 ../../general/remain.g6
echo 'PASS two extended schedules, 137 remain'
