#!/usr/bin/env bash
# Numerical generation only. Run inside a fresh Worldstream checkout.
set -euo pipefail
cd "$(dirname "$0")"/..
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search/propose_basis.py
mkdir -p engine
cp ../push/entry/{check16.py,codec.py,saddle.txt,reference.txt} engine/
cp -r ../push/entry/search engine/
cd engine/search
python3 -B setup.py "${N15_REFERENCE:-$HOME/Thomson-15-Points/Certificates/Reference}"
make -C ref/reduction/day/solver CXX=g++
bash run.sh polish.py build
g++ -O3 -march=native -ffast-math -std=c++17 -shared -fPIC jac.cpp -o jac.so
python3 -B ../../search/prepare.py
propose() {
    local name=$1 mode=$2 degree=$3 order=$4 price=$5
    bash run.sh propose.py "$name" 0 "$degree" "$mode" "$order" "$price" 1
    python3 -B pack.py "$name" "../../proposed/$mode.xz" 8 .0000002 40 .0000000001
}
propose m22 core52 6 10 .0075
propose s24 orbit 6 10 .010
propose s1 ell 6 10 .040
propose fl24 floors 6 10 .010
propose d24 uniform 8 11 .010
