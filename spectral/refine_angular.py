"""Recheck selected near misses on a finer angular grid; recompute each from scratch."""
from fractions import Fraction as Q
import json
from pathlib import Path
import numpy as np
from replay import decode
import angles_exact as exact
idx=[185,345,122,11,290,101,346,80]
data=np.fromfile('gap44-left.g6','u1').reshape(-1,37)
left=Path('recorded-angular44-left.g6').read_bytes().splitlines(keepends=True)
exact.ASSUME_GAP=True
exact.LO=exact.NON=Q(44,100)
tab=exact.tables(196,1024)
for j in idx:
    path=Path(f'angular44/{j:03}.json')
    raw=data[j].tobytes()
    assert json.loads(path.read_text())['g6'].encode('ascii')+b'\n'==raw
    assert raw in left
    if exact.check(path,tab):left.remove(raw)
A,D=decode(np.frombuffer(b''.join(left),'u1').reshape(-1,37))
for k in (6,7):print('max degree',k,'remaining',sum(D.max(1)==k))
Path('refined-left.g6').write_bytes(b''.join(left))
