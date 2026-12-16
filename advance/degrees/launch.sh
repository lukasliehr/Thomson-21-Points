#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
src=${1:-../../census/plantri58.tar.gz}
echo "e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  $src"|sha256sum -c
tar xf "$src"
python3 inc.py price.json > price.h
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../screen.c -o first plantri58/plantri.c
mkdir -p formed
seq 0 15 | xargs -P "${WORKERS:-12}" -n 1 bash -c './first -c4g 21 "$1/16" > "formed/$1.g6" 2>"formed/$1.log"' _
cat formed/{0..15}.g6 > all.g6
wc -l all.g6
