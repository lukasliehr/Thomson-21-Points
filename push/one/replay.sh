#!/bin/bash
# Needs push/runner.sh prepare and push/tail/prepare.sh all.
set -euo pipefail
cd "$(dirname "$0")"/../fast
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
jobs=${WORKERS:-8}
tar xfO ../../spectral/graphs.tar.xz tri7.g6 > one7.g6
echo '62fe547d1a7edf78bda6a4c108d105e9ce07b5fb6bff48bd63a6272e88dcd040  one7.g6'|sha256sum -c
python3 -u day.py --output one-audit --source one7.g6 --workers "$jobs" --chunk 48 "$@"
python3 -u audit_day.py --output one-audit --source one7.g6 --chunk 48
for j in 1 2 3;do cmp one-audit/0000/$j.g6 ../one/$j.g6;done
cd ../diagonal
cp ../tail/{tab96-640.bin,bd96.bin} .
python3 extra.py 96
TUNE='10=1 5=.020 3=.85 13=-1 9=19 7=.001 8=.0002 14=.000032' python3 fast.py ../one/3.g6 one4.g6 0 96 "$jobs" 36 12 950 1050 1300 1 1
cmp one4.g6 ../one/4.g6
cd ../tail
python3 apply.py ../one/4.g6 ../one/certs --workers "$jobs" --verify
cd ../force
bash build.sh
python3 many.py ../one/certs/open.g6 ../one/bits --workers "$jobs" --verify
