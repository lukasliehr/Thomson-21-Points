"""Check cardinalities, split by degree, and (for fresh low-degree census) full bytes."""
from pathlib import Path
import numpy as np
import sys
sys.path.insert(0,'../spectral')
from replay import decode
if not __debug__:raise RuntimeError('Assertions required')
def records(f):return np.fromfile(f,'u1').reshape(-1,37)
def counts(f):
    r=records(f)
    cnt=np.zeros(8,dtype='i8')
    for start in range(0,len(r),6000):
        A,D=decode(r[start:start+6000])
        assert (D>=4).all() and (D.sum(1)==114).all()
        assert ((A@A)[A==1]==2).all()
        j=(D==7).sum(1)
        assert ((D==4).sum(1)+j<=8).all() and (j<8).all()
        cnt+=np.bincount(j,minlength=8)
    return cnt
a=records('small.g6')
A,D=decode(a)
for i in [6,7]:
    assert a[D.max(1)==i].tobytes()==Path(f'../spectral/tri{i}.g6').read_bytes()
t=counts('small.g6')+sum(counts(f't{i}.g6') for i in range(12))
assert list(t)==[1174,18337,129675,403848,256259,10536,0,0]
print('By number of degree-seven vertices',list(map(int,t)),'total',int(t.sum()))
assert len(records('open.g6'))==41
for s in ('r','s','z'):
    print(s,sum(len(records(f'{s}{i}.g6')) for i in range(12)))
print('PASS: the low-degree census matches the input lists byte for byte')
