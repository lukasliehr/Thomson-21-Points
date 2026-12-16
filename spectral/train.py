"""Numerical proposal only. The actual tests recompute all bounds from rational input."""
import sys
import numpy as np
from numpy.polynomial import Chebyshev as Cheb
from historical import Hist,args
from bins import rows,histogram
from pathlib import Path
N=21
ii,jj=np.triu_indices(N,1)
def sample(m,levels=range(2,7),n4=7):
    blocks=[]
    for level in levels:
        path=Path(f"21-r{level}.g6")
        if not path.stat().st_size:continue
        G=rows(path)
        v=(G.sum(1)==4).sum(1)
        G=G[v<=n4][:m]
        if len(G):blocks.append(G)
    return np.concatenate(blocks)
def info(v):
    e,z=divmod(v,35);d,c=divmod(z,7)
    return e,c,d+8
def classes(A):
    deg=A.sum(1)
    return (35*A[:,ii,jj]+7*(deg[:,ii]+deg[:,jj]-8)+(A@A)[:,ii,jj]).astype(int)
def center(v):
    e,c,d=info(v)
    lookup=[-.67,-.115,.145,.2,.24,.26,.27,.711,.69,.65]
    delta=[.015,.082,.068,.07,.07,.07,.07,.008,.015,.029]
    return lookup[c+7*e]+(10-d)*delta[c+7*e]
class RankHist(Hist):
    def __init__(self,a,eta):
        H=histogram(sample(2000,levels=[3,4,5,6]))[0]
        np.savez(f'bin{a.bins}.npz',H=H)
        super().__init__(a)
        self.extra=[]
        for e,c,d,counts,val,lo,hi in self.pair_data:
            x=Cheb([(self.lo[e]+self.hi[e])*.5-center(35*e+7*(d-8)+c),(self.hi[e]-self.lo[e])*.5])
            self.extra.append(x*x*eta)
    def matrix(self,p,T):
        A,b,r=super().matrix(p,T)
        start=r
        for q,z in zip(self.extra,T):
            b[start:start+len(z)]-=30*q(z)/(self.N-2)
            start+=len(z)
        return A,b,r
    def pair_cuts(self,x,T):
        best=0
        for idx,(e,c,d,w,v,lo,hi) in enumerate(self.pair_data):
            o=self.f+3*e*self.a.J
            co=w@x[o:o+3*self.a.J].reshape(3,self.a.J)
            co[0]+=self.cuts[idx]
            pol=Cheb(co)+self.extra[idx]
            t=pol.deriv().roots()
            t=t[np.isreal(t)].real
            t=t[(t>lo)&(t<hi)]
            store=np.r_[lo,hi,t]
            bad=pol(store)
            T[idx]=np.unique(np.r_[T[idx],store[bad>1.e-10]])
            best=min(best,-bad.max())
        return best
if __name__=='__main__':
    eta=float(sys.argv.pop(1))
    RankHist(args(),eta).run()
