#!/bin/bash
# Optional proposal library for a fresh writable output directory on Worldstream.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
base=$(cd "$(dirname "$0")" && pwd)
source_dir="$base/../../push/tail"
mkdir -p "$1"
cd "$1"
mkdir strict
fit=(g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -shared -fPIC)
check=(g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -shared -fPIC)
"${fit[@]}" "$source_dir/optimize.cpp" -o opt.so
python3 -B "$base/model.py"
"${fit[@]}" model.cpp -o model.so
cd strict
cp "$source_dir"/{graph.hpp,tables.py,boundary.py,extra.py} .
python3 -B "$base/patch.py"
python3 -B "$base/message.py"
"${check[@]}" verify.cpp -o replay.so
"${check[@]}" message.cpp -o ../msg.so
python3 -B -u tables.py 96 640
python3 -B -u boundary.py 96
python3 -B -u extra.py 96
cd ..
ln -s strict/*.bin .
