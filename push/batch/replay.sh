#!/bin/bash
# Run from a scratch extraction of the new package, after push/fast/replay.sh.
set -euo pipefail
cd "$(dirname "$0")"/../fast
if test -x "$HOME/N16/env/py/bin/g++"; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
n=${WORKERS:-8}
test -f enhanced/tab96-640.bin
for j in 89 337 585 833 257 742; do
    size=48
    if [[ "$j" == 257 ]];then size=256;fi
    if [[ "$j" == 742 ]];then size=128;fi
    python3 -u mass.py --output "checks-$j" --workers "$n" --chunk "$size" --start "$j" --stop "$((j+1))" "$@"
    python3 -u aggregate.py --output "checks-$j" --chunk "$size" --start "$j" --stop "$((j+1))"
done
cat checks-{89/0089,337/0337,585/0585,833/0833,257/0257,742/0742}/3.g6 > union-check.g6
cmp union-check.g6 ../batch/union.g6
cd enhanced
TUNE='10=1 5=.020 3=.85 13=-1 9=19 7=.001 8=.0002 14=.000032' python3 -u fast.py ../union-check.g6 checked-union.g6 0 96 "$n" 36 12 950 1050 1300 1 1
cmp checked-union.g6 ../../batch/remaining.g6
echo 'PASS: six full shards, 119 open after four passes'
