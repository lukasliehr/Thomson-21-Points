"""Cache verified function values, to be constructed anew on replay."""
import numpy as np,sys
from flint import arb,ctx
ctx.prec=96
P=1<<28
def floor(x):
    y=x*P
    k=int(y.lower().floor().unique_fmpz())
    assert k<=y and y<=k+2 and abs(k)<=4*P
    return k
def make(n,lo=440):
    v=[(arb(lo)+arb(792-lo)*k/n)/1000 for k in range(n+1)]
    s=[(1-x*x).sqrt() for x in v]
    a=[1/(2+2*x).sqrt() for x in v];b=[1/(2-2*x).sqrt() for x in v]
    tab=np.empty((n+1,n+1,n+1,4),dtype='int32')
    for j,p in enumerate(v):
        for k,q in enumerate(v[:j+1]):
            pq=p*q; h=1/(s[j]*s[k])
            u=p+q; w=q-p
            for i,t in enumerate(v):
                angle=floor(((t-pq)*h).acos())
                x=u*a[i]; y=w*b[i]
                z=(1-x*x-y*y).sqrt()
                r=floor(x); d=floor(y); e=floor(z)
                tab[i,j,k]=angle,r,d,e
                if j!=k:tab[i,k,j]=angle,r,-d-2,e
    np.save(f'tab{n}.npy',tab)
if __name__=='__main__':make(*map(int,sys.argv[1:]))
