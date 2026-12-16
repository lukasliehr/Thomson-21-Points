"""Unique common neighbor fixes the orientation of the anchor plane."""
import numpy as np
from anchor import Anchor
import anchor,sys,tp
class Odd(Anchor):
    def __init__(self,N,K,top,theta,t,common,stationary=1):
        super().__init__(N,K,top,theta,t,1,stationary)
        assert common==1
        self.nk=[i+1+int(k>0) for k,i in enumerate(self.m.nk)]
        self.off=[5+self.m.H]
        self.normal=[]
        for k,n in enumerate(self.nk):
            r=self.m.nk[k]
            self.normal.extend(range(self.off[-1],self.off[-1]+r*(r+1)//2))
            self.off.append(self.off[-1]+n*(n+1)//2)
        self.map=[0]+list(range(5,5+self.m.H))+self.normal+list(range(self.off[-1],self.off[-1]+self.m.lpdeg))
        self.nvar=self.off[-1]+self.m.lpdeg
    def domain(self,a,b):
        V=super().domain(a,b)
        X=V[V[:,2]==0]
        return np.vstack([np.c_[V,np.ones(len(V))],np.c_[X,-np.ones(len(X))]])
    def rows(self,S,V):
        m=self.m;N,K=m.N,m.K;M=N-2
        t=self.t;a,b,h,sign=V.T
        W=np.r_[S,np.c_[a,b,np.full(len(a),t)]]
        G,f=m.rows(*W.T)
        A=np.zeros((len(W),self.nvar))
        A[:,self.map]=G
        A[:,1]=-1
        T=A[len(S):]
        T[:,1]+=m.ntri/M
        T[:,2]=(b-t*a)*tp.fpot(a,3)+(a-t*b)*tp.fpot(b,3)+(1+t)*tp.fpot(t,1)/M
        T[:,3]=h-1/M
        w=sign*np.sqrt(np.maximum(0,(1-a*a)-(b-t*a)**2/(1-t*t)))
        T[:,4]=w*(tp.fpot(a,3)+tp.fpot(b,3))
        qa=(b-t*a)/np.sqrt(1-t*t)+1j*w
        qb=(a-t*b)/np.sqrt(1-t*t)+1j*w
        pa,pb,pt=m.radial(a),m.radial(b),m.radial(np.array([t]))
        for k,r in enumerate(m.nk):
            q=qa**k*pa[:r]+qb**k*pb[:r]+2*pt[:r]*(1-t*t)**(k/2)/M
            h=self.off[k]+r*(r+1)//2
            T[:,h:h+r]=np.sqrt(2.)*q.real.T
            T[:,h+r]=-2./M
            if k:
                T[:,h+r+1:h+r+1+r]=np.sqrt(2.)*q.imag.T
                T[:,h+2*r+2]=-2./M
        return A,f
if __name__=="__main__":
    anchor.Anchor=Odd
    N,K=map(int,sys.argv[1:3])
    top,theta,t=map(float,sys.argv[3:6])
    anchor.run(N,K,top,theta,t,1,int(sys.argv[6]))
