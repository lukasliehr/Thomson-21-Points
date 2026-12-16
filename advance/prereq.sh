#!/bin/bash
# Global geometric and combinatorial premises. Run on a scratch copy.
set -euo pipefail
cd "$(dirname "$0")"/..
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash structure/check.sh --aux
python3 cover/check_constant.py
(cd geometry
 g++ -O3 -std=c++20 bern.cpp -o bern
 g++ -O3 -std=c++20 ../structure/counts/ref/bern.cpp -o counts-bern
 python3 -u verify.py
 python3 -u corollaries.py ./counts-bern)
bash push/structure/check.sh
echo 'PASS structural witnesses and constants'
