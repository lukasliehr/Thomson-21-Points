"""Generate one-change contact matrices for every remaining triangulation.
The inputs describe templates. This test makes no claim that every
nontriangulated map completes or simplifies to a retained triangulation.
"""
from pathlib import Path
import numpy as np
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
from replay import decode
def encode(A):
    a=A[np.tril_indices(21,-1)].reshape(35,6)
    return bytes([84])+(63+a@np.array([32,16,8,4,2,1])).astype("u1").tobytes()+b'\n'
def run():
    data=np.fromfile('../hinges/after.g6',dtype='u1').reshape(-1,37)
    assert len(data)==36
    graphs,D=decode(data)
    for k in ('hole','cross'):
        records=[];log=[]
        for key,(a,row) in enumerate(zip(graphs,data)):
            assert row.tobytes()==encode(a)
            for i,j in combinations(range(21),2):
                if not a[i,j]:continue
                l,r=np.flatnonzero(a[i]&a[j])
                assert a[l,r]==0
                b=a.copy()
                if k=='hole':
                    b[i,j]=b[j,i]=0
                else:
                    b[r,l]=b[l,r]=1
                    # An erased crossing diagonal has just two common neighbors.
                    if (b@b)[l,r]!=2:continue
                d=b.sum(1)
                if d.min()<4 or d.max()>7 or ((d==4)|(d==7)).sum()>8:continue
                records.append(encode(b))
                log.append(f'{key} {i} {j} {l} {r}\n')
        Path(k+'.g6').write_bytes(b''.join(records))
        Path(k+'.txt').write_text(''.join(log))
        print(k,len(records),'of which from candidate',sum(s.startswith('14 ')for s in log))
if __name__=='__main__':run()
