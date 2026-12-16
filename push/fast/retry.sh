#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B enhanced.py
cd enhanced
bash build.sh
cp ../bd96.bin .
python3 -B - <<'PY'
from tables import *
n=96;m=640
with open('../tab96-640.bin','rb') as old,open('tab96-640.bin','wb') as out:
    out.write(old.read(12))
    for k in range(19):
        V=radials(k,n if k==18 else m)
        prev=old.read(V.nbytes)
        if k==18:assert prev==V.tobytes()
        V.tofile(out)
    out.write(old.read())
PY
TUNE='10=1 5=.020 3=.85 13=-1 9=19 7=.001 8=.0002 14=.000032' python3 -B fast.py ../last-b.g6 sharp-left.g6 0 96 "${WORKERS:-4}" 36 12 950 1050 1300 1 1 |tee sharp.log
