"""Numerical proposal on the relaxed two-colour intervals [-1,a], [.35,b]."""
import sys
import numpy as np
from pathlib import Path
src=Path('historical.py').read_text()
src=src.replace('maxdeg=6;\')','maxdeg=6;\').replace("l=e?a:-1.", "l=e?.35:-1.")')
src=src.replace('hist.so','overlap.so').replace('hist_cc.cpp','overlap_cc.cpp')
src=src.replace('self.lo,self.hi=([-1,a.a],[a.a,a.b])','self.lo,self.hi=([-1,.35],[a.a,a.b])')
src=src.replace('2*c*a.a*a.a','2*c*.35*.35')
src=src.replace('good&=(grid[:,0]>=grid[:,1]-1.e-10)&(grid[:,1]>=grid[:,2]-1.e-10)','good&=((j==2)|(grid[:,0]>=grid[:,1]-1.e-10))&((j==1)|(grid[:,1]>=grid[:,2]-1.e-10))')
src=src.replace('np.sort(np.cos(', 'sort_sub(j,np.cos(')
src=src.replace("if __name__=='__main__': Hist(args()).run()",'')
def sort_sub(j,u):return np.r_[np.sort(u[:3-j]),np.sort(u[3-j:])]
src=src.replace('range(8,13)','range(8,15)').replace('35*e+7*(d-8)+c','56*e+8*(d-8)+c')
exec(compile(src,"overlap", "exec"))
def allowed(self,j,p):
    u,v,w=p.T; ok=(1-u*u-v*v-w*w+2*u*v*w>=-1.e-11)&((j==2)|(u<=v+1.e-10))&((j==1)|(v<=w+1.e-10))
    return p[ok]
search.Model.box=lambda self,j:[(-1.,self.a)]*(3-j)+[(.35,self.b)]*j
search.Model.allowed=allowed
from train import RankHist
class Test(RankHist,Hist):
    def __init__(self,a,eta):
        Hist.__init__(self,a)
        from train import Cheb
        self.extra=[]
        for e,c,d,counts,val,lo,hi in self.pair_data:
            x=Cheb([(self.lo[e]+self.hi[e])*.5-[[-.67,-.115,.145,.2,.24,.26,.27,.28],[.711,.69,.65]][e][c]+(d-10)*[[.015,.082,.068,.07,.07,.07,.07,.07],[.008,.015,.029]][e][c],(self.hi[e]-self.lo[e])*.5])
            self.extra.append(x*x*eta)
    def matrix(self,p,T):
        A,b,r=Hist.matrix(self,p,T)
        start=r
        for q,z in zip(self.extra,T):
            b[start:start+len(z)]-=30*q(z)/(self.N-2)
            start+=len(z)
        return A,b,r
    tri_cuts=Hist.tri_cuts
if __name__=='__main__':
    from bins import rows as read_g6
    from bins import histogram
    a=args()
    A=read_g6('training.g6')
    D=A.sum(1)
    A=A[D.max(1)==7]
    print('training',len(A),flush=True)
    i,j=np.triu_indices(21,1); d=A.sum(1)
    lab=56*A[:,i,j]+8*(d[:,i]+d[:,j]-8)+(A@A)[:,i,j]
    np.savez(f'bin{a.bins}.npz',H=np.bincount(lab.ravel(),minlength=112)[None]/len(A))
    Test(a,float(os.getenv('ETA','.01'))).run()
