#!/bin/bash
# Run in a scratch copy. Input witnesses are opt54.json, price.json and ledger.json.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export WORKERS=${WORKERS:-16}
cp ../../push/tail/{tables.py,extra.py,boundary.py} .
cp price.json proposed.json
python3 -u tables.py 96 640
python3 -u boundary.py 96
python3 -u extra.py 96
python3 -u prices.py 96 opt54.json
cmp proposed.json price.json
python3 -u cube.py 96 opt54.json 6 14
echo 'e3dd21fbee9ff8f17ef83b8f9f60a4c5c13a2671aae9766788f7428c9bc7b1d7  cube20.bin' | sha256sum -c
bash launch.sh
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 agree.cpp -o agree
mkdir -p cleared
seq 0 15 | xargs -P "$WORKERS" -n1 bash -c './agree cube20.bin formed/$1.g6 cleared/$1.g6 3 35 > cleared/$1.log' _
cat cleared/{0..15}.g6 > grouped.g6
python3 -u census.py
