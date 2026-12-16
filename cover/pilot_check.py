"""Check ten full-range 21-vertex covers using the same two-face verifier."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'hinges'))
import check as c
from fractions import Fraction as Q
from table3 import make
import numpy as np
import multiprocessing
c.LO=Q(299,1000)
c.WIDE=True
n=184
make(n,299)
c.data=np.fromfile('trial.g6','u1').reshape(-1,37)
assert len(c.data)==10
c.init(n)
with multiprocessing.get_context('fork').Pool(3) as pool:
    ok=pool.map(c.certificate,range(10))
print('Accepted',sum(ok),'of 10')

assert sum(ok)==4
