#!/bin/bash
# Needs the 96-node tables generated in advance/degrees. Run on a scratch copy.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export WORKERS=${WORKERS:-14}
mkdir -p integer
cd integer
cp ../../push/tail/graph.hpp .
cp ../degrees/{bd96.bin,tab96-640.bin,extra96.bin} .
python3 ../difficult/patch.py
python3 ../change/patch.py
python3 ../change/bonusgen.py
g++ -std=c++20 -O3 -DSCALAR -fPIC -shared extra.cpp -o replay.so
python3 -u ../difficult/check.py ../middle/m5.g6 ../middle/high
test ! -s ../middle/high/open.g6
python3 -u ../difficult/check.py ../middle/low3.g6 ../compact
cat ../difficult/{six,one}.g6 |cmp - ../compact/open.g6
python3 -u ../change/verify.py
python3 -u ../change/holes.py
python3 -u ../change/seal.py
python3 -u ../difficult/labels.py
echo 'PASS conditional certificates, final 25 and matching restriction'
