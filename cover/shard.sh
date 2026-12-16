#!/usr/bin/env bash
# Independent optional experiment. Run in an extracted copy of the package on Worldstream.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++"; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(mktemp -d "$PWD"/.shard.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cd "$work"
echo 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  ../../census/plantri58.tar.gz'|sha256sum -c
tar xf ../../census/plantri58.tar.gz plantri58/plantri.c
cp ../eight.c .
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../eight.c -o tri8 plantri58/plantri.c
./tri8 -c4 -g 21 41/1000 > stratum.g6
cp ../../spectral/{prepare.py,fast16.cpp,minimum16.cpp} .
python3 prepare.py 21 6 stable
python3 ../simple.py "${WORKERS:-4}"
cmp simple-left.g6 ../simple-left.g6
python3 ../sharp.py "${WORKERS:-4}"
cmp sharp-left.g6 ../sharp-left.g6
echo 'PASS: degree-eight shard, 7784 open after two types of univariate comparison.'
