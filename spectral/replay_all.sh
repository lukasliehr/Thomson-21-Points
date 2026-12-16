#!/bin/bash
# Execute from spectral/ on a copy. Optional WORKERS sets the number of angular workers.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -x "$HOME/N16/env/py/bin/g++" ]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
bash setup_standalone.sh
tar xf graphs.tar.xz
tar xf angular44.tar.xz
python3 -B curves.py bern hist44.json fresh.hist 0 contact44
python3 -B curves.py bern rank44.json fresh.rank 100 contact44
cmp fresh.hist hist44.table
cmp fresh.rank rank44.table
python3 -B replay.py --hist fresh.hist --rank fresh.rank --out sample.tmp 21-r*.g6
python3 -B label.py contact44 sample.tmp --out end.tmp
cmp end.tmp sample44-end.g6
python3 -B replay.py --hist fresh.hist --rank fresh.rank --out tri.tmp tri6.g6 tri7.g6
python3 -B label.py contact44 tri.tmp --out end.tmp
cmp end.tmp tri44-end.g6
python3 -B label.py gap44 end.tmp --it 190 260 330 --out gap.tmp
cmp gap.tmp gap44-left.g6
python3 -B all_angles.py verify "${WORKERS:-1}" 120
cmp angular44-left.g6 recorded-angular44-left.g6
python3 -B angles_exact.py narrow 128 trial-narrow-*.json | tee narrow.tmp
grep -q 'passed 7 of 10' narrow.tmp
python3 -B refine_angular.py
cmp refined-left.g6 recorded-refined-left.g6
