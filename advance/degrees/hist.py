"""Exploratory count of degree, face and common-neighbor patterns."""
import numpy as np,itertools
from pathlib import Path
from collections import Counter
import sys
def summary(file):
    b=Path(file).read_bytes()
    T=np.frombuffer(b,'u1').reshape(-1,37)
    n=len(T)
    A=np.zeros((n,21,21),'i1')
    A[:,*np.tril_indices(21,-1)]=np.unpackbits((T[:,1:-1]-63)[:,:,None],axis=-1)[:,:,2:].reshape(n,210)
    A+=A.transpose(0,2,1)
    D=A.sum(1)
    assert np.all((D>=4)&(D<=8)) and np.all(D.sum(1)==114)
    mask=np.einsum('abc,c->ab',A,1<<np.arange(21))
    a,b,c=np.array(list(itertools.combinations(range(21),3))).T
    # Link opposite each vertex on the other side of a face.
    f,i=np.nonzero(A[:,a,b]&A[:,b,c]&A[:,a,c])
    assert len(f)==38*n
    v=np.stack([a[i],b[i],c[i]],1)
    q=np.roll(v,-1,1);u=np.roll(v,1,1)
    x=mask[f[:,None],q]&mask[f[:,None],u]
    z=np.log2(x^(1<<v)).astype('i')
    d=D[f[:,None],v]
    other=D[f[:,None],z]
    C=A@A
    r=np.zeros_like(A)
    for k in range(3):np.add.at(r,(f,v[:,k],z[:,k]),1)
    assert np.all(r==r.transpose(0,2,1))
    i,j=np.triu_indices(21,1)
    ii=(mask[:,i]&mask[:,j])
    h=np.zeros_like(ii)
    for k in range(21):
        h+=(((ii>>k)&1)*((mask[:,k,None]&ii)==0))
    c=C[:,i,j]
    fail1=(c>4).any(1)
    fail2=(h>=3).any(1)
    fail=fail1|fail2
    print(file,n,'fail',fail1.sum(),fail2.sum(),fail.sum(),'degs',np.bincount(D.max(1)))
    cn=(c.astype('i')*100+r[:,i,j]*10+h)
    cn[~(A[:,i,j]==0)]=-1
    print('Nonedges',np.unique(cn[~fail],return_counts=True))
    print('Degree',np.bincount(D[~fail].ravel())/(~fail).sum())
    np.savez(Path(file).stem+'.npz',D=D,face=d.reshape(n,38,3),opp=other.reshape(n,38,3),cn=cn,fail=fail)
if __name__=='__main__':
    for f in sys.argv[1:]:summary(f)
