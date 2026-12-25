"""Numerical higher-degree search with selected endpoint degrees."""
from design import *
import design
def caps():
 def fdeg(m,a,b,k):
    degree=5 if (Z@Z.T)[a,b]>.30 else 4
    return degree-k
 QuickModel.fdeg=fdeg
def refine():
 oldsolve=NT.solve
 def solve2(self,rhs):
    a=self.f.A
    u=oldsolve(self,rhs)
    if not hasattr(self,'info'):return u
    tol=1e-10*max(1.,np.linalg.norm(rhs))
    e=rhs-a.T@self.nr(a@u)
    for _ in range(3):
        ne=np.linalg.norm(e)
        if ne<tol:break
        v=u+oldsolve(self,e)
        r=rhs-a.T@self.nr(a@v)
        if np.linalg.norm(r)>=ne:break
        u,e=v,r
    return u
 NT.solve=solve2
import core
from core import pointer,bt
def regularize(eps):
 def stable(self):
    if hasattr(self,'fact'):del self.fact
    if hasattr(self,'ops'):del self.ops
    big=np.zeros(self.tot)
    assert not core.lib.accumulate(len(self.aux[0]),*[pointer(x) for x in self.aux],pointer(self.D),pointer(big))
    g=self.ng
    G=big[:g*g].reshape(g,g)
    ops=[]
    diag=np.diag_indices(g)
    G[diag]+=eps*np.maximum(G[diag],1e-14)
    for ci,pr,idx in self.local:
        sub=big[idx];p=ci.shape[1];r=sub.shape[-1]
        jj=np.arange(r)
        sub[:,jj,jj]+=eps*np.maximum(sub[:,jj,jj],1e-16)
        ee=sub[:,:p,:p]
        if pr.shape[1]:
            B=sub[:,p:,:p];C=sub[:,p:,p:]
            d=np.maximum(np.diagonal(C,axis1=1,axis2=2),1e-22)**-.5
            C=C*d[:,:,None]*d[:,None,:]
            scale=d[:,:,None]*B
            # Solve each right side directly to avoid forming C^-1 B by multiplication.
            Z=np.linalg.solve(C,scale)*d[:,:,None]
            R=np.linalg.inv(C)*d[:,:,None]*d[:,None,:]
            ee-=bt(B)@Z
            ops.append((ci,pr,R,Z))
        np.add.at(G,(ci[:,:,None],ci[:,None,:]),ee)
    self.ops=ops
    return G
 NT.hess=stable
def solve(args):
 name,D,L,price,fl=args
 caps();refine();regularize(2.e-13)
 cfg,m,f,h=buildx(name,int(D),int(L),price,fl)
 start=time.monotonic();U=cfg['reference']
 best=-1e30
 for i in range(58):
    if Path(name+'.stop').exists():break
    try:h.iter()
    except (ValueError,np.linalg.LinAlgError) as e:
       print('stop',str(e));break
    pp,dd,gap,r1,r2=h.cost()
    print('%d %.2f pp %.12f dd %.12f gap %.3g %.3g %.3g'%(i+1,time.monotonic()-start,pp-U,dd-U,gap,r1,r2),flush=True)
    if r2<.05 and r1<.0005 and dd>best:
       best=dd;np.save(name+'.npy',h.z);np.save(name+'x.npy',h.x)
    if i>=25 and i%3==1:
       np.save(name+'.%d.npy'%(i%6),h.z)
    if pp-dd<3e-7 and gap<1e-10 and r1<1e-5:break
 print(name,'best',best,dict(h.tm),flush=True)
if __name__=='__main__':solve(sys.argv[1:])
