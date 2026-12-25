"""Higher-degree runs: cell.py / cellb.py configuration with iterative refinement and a small regularisation of the elimination."""
from cell import *
import core
from core import pointer,bt
def refine():
    oldsolve=NT.solve
    def solve2(self,rhs):
        a=self.f.A; u=oldsolve(self,rhs)
        if not hasattr(self,'info'): return u
        tol=1e-10*max(1.,np.linalg.norm(rhs)); e=rhs-a.T@self.nr(a@u)
        for _ in range(3):
            ne=np.linalg.norm(e)
            if ne<tol: break
            v=u+oldsolve(self,e); r=rhs-a.T@self.nr(a@v)
            if np.linalg.norm(r)>=ne: break
            u,e=v,r
        return u
    NT.solve=solve2
def regularize(eps):
    def stable(self):
        for q in ('fact','ops'):
            if hasattr(self,q): delattr(self,q)
        big=np.zeros(self.tot)
        assert not core.lib.accumulate(len(self.aux[0]),*[pointer(x) for x in self.aux],pointer(self.D),pointer(big))
        g_=self.ng; G=big[:g_*g_].reshape(g_,g_); ops=[]; diag=np.diag_indices(g_); G[diag]+=eps*np.maximum(G[diag],1e-14)
        for ci,pr,idx in self.local:
            sub=big[idx]; p=ci.shape[1]; r=sub.shape[-1]; jj=np.arange(r); sub[:,jj,jj]+=eps*np.maximum(sub[:,jj,jj],1e-16); ee=sub[:,:p,:p]
            if pr.shape[1]:
                B=sub[:,p:,:p]; C=sub[:,p:,p:]; d=np.maximum(np.diagonal(C,axis1=1,axis2=2),1e-22)**-.5; C=C*d[:,:,None]*d[:,None,:]
                Z_=np.linalg.solve(C,d[:,:,None]*B)*d[:,:,None]; R=np.linalg.inv(C)*d[:,:,None]*d[:,None,:]; ee-=bt(B)@Z_; ops.append((ci,pr,R,Z_))
            np.add.at(G,(ci[:,:,None],ci[:,None,:]),ee)
        self.ops=ops
        return G
    NT.hess=stable
if __name__=='__main__':
    refine(); regularize(2e-13)
    import cellb
    name=sys.argv[1]; s=json.loads(sys.argv[2]) if sys.argv[2][0]=='{' else json.loads(Path(sys.argv[2]).read_text())
    cfg,G,c,lo,hi=setup(name,s); cellb.solve(name,s,cfg,G,c)
