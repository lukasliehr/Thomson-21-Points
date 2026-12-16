#!/bin/bash
set -euo pipefail
gcc -O2 -march=native -DMAXN=22 -DPLUGIN=../tri.c -o tri plantri58/plantri.c
./tri -c4 -g 21 > tri.g6
wc -l tri.g6
python3 -B - <<'PY'
from replay import decode
import numpy as np
raw=np.fromfile('tri.g6','u1').reshape(-1,37)
_,D=decode(raw)
for k in (6,7):
    raw[D.max(1)==k].tofile(f'tri{k}.g6')
PY
