#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
work=$(mktemp -d "$PWD"/.verify.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp graph.hpp *.cpp *.py run.sh stage4.sh build.sh "$work/"
cp ../../geometry/max6.g6 "$work/all.g6"
cd "$work"
bash build.sh
for n in 24 36 48; do
    python3 tables.py "$n" "$((n*8))"
    python3 boundary.py "$n"
done
bash run.sh
for n in 1 2 3; do cmp r"$n".g6 ../r"$n".g6; done
bash stage4.sh
cmp r4.g6 ../r4.g6
echo "PASS: 1174 maximum-degree-six completions reduce to 336."
