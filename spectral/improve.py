"""Numerical joint factor/rank test. All printed margins are collocation estimates."""
from label import *
from numpy.polynomial.legendre import legvander
def trial_data(name,r,it=[190,260,330]):
    A,D=decode(r)
    types=np.where(A[:,ii,jj],8,(A@A)[:,ii,jj]).astype('u1')
    lib=ct.CDLL('./lib21_6_stable.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    domains=np.array(lookup(name),float)
    grids=domains[types]
    Fs=np.empty((len(r),sum(RANKS),21))
    vals=[fast(g.ctypes.data,F.ctypes.data,*it,.025,3) for F,g in zip(Fs,grids)]
    Z=np.array([F.transpose(0,2,1)@F for F in np.split(Fs,np.cumsum(list(RANKS))[:-1],axis=1)])
    return A,D,np.array(vals),Z,grids
def projection(X,k=3):
    ev,U=np.linalg.eigh(X)
    ev=ev[:,::-1][:,:k]; U=U[:,:,::-1][:,:,:k]
    t=np.max((np.cumsum(ev,axis=1)-21)/np.arange(1,k+1),axis=1)
    z=np.maximum(ev-t[:,None],0)
    M=(U*z[:,None,:])@U.transpose(0,2,1)
    value=.5*((z*z).sum(1)-21)-(ev*z).sum(1)
    return value,-M
def mean_mat(A,D):
    e=A[:,ii,jj]; c=(A@A)[:,ii,jj]; d=D[:,ii]+D[:,jj]
    center=np.array([-.67,-.115,.145,.2,.24,.26,.27,.28,.711,.69,.65,.63,.61,.60,.59,.58])
    delta=np.array([.015,.082,.068,.07,.07,.07,.07,.07,.008,.015,.029,.03,.03,.03,.03,.03])
    v=8*e+c
    M=np.zeros_like(A,dtype=float); M[:,ii,jj]=center[v]+(10-d)*delta[v]
    M+=M.transpose(0,2,1); M+=np.eye(21)
    return M
def run(A,D,Z,grids,eta=.005,maxiter=45,momentum=.57,step=.46,ng=65,l=1):
    m=len(A); j=np.arange(21)
    nz=len(Z)
    t=np.linspace(grids[...,0],grids[...,1],ng,axis=-1)
    P=legvander(t,nz)[...,1:]
    R=P[...,l-1]
    co=Z[:,:,ii,jj].transpose(1,2,0)
    loss=(2-2*t)**(-.5)-2*(P*co[:,:,None,:]).sum(3)
    const=-np.trace(Z,axis1=-2,axis2=-1).sum(0)-167.6416224
    init=const+loss.min(2).sum(1)
    H=loss/eta-R*R
    X=legvander(mean_mat(A,D),l)[...,l]
    prev=X.copy()
    best=np.full(m,-np.inf)
    for it in range(maxiter):
        penalty,g=projection(X-Z[l-1]/eta,2*l+1)
        if it in (0,1,2,3,5,8,12,16,24,32,maxiter-1):
            bound=const+eta*(penalty+np.trace(X,axis1=1,axis2=2)+(H+2*X[:,ii,jj,None]*R).min(2).sum(1))
            best=np.maximum(best,bound)
        X+=step*(g+np.eye(21))
        b=X[:,ii,jj]
        lo=-np.ones_like(b);hi=np.ones_like(b)
        for k in range(10):
            mid=(lo+hi)/2
            idx=(H+2*(b+step*mid)[:,:,None]*R).argmin(2)
            v=np.take_along_axis(R,idx[:,:,None],axis=-1)[:,:,0]
            lo=np.where(v>=mid,mid,lo); hi=np.where(v<=mid,mid,hi)
        X[:,ii,jj]=X[:,jj,ii]=b+step*(lo+hi)/2
        X,prev=X+momentum*(X-prev),X.copy()
    def q(v):return np.percentile(v,[5,50,95]).round(5)
    print('eta',eta,'l',l,'m',m,'base',q(init),'gain',q(best-init),'final',q(best),'passed',np.sum(best>0),flush=True)
    return best
if __name__=='__main__':
    r=np.fromfile(sys.argv[1],'u1').reshape(-1,37)
    name=sys.argv[2]; num=int(sys.argv[3])
    r=r[np.random.default_rng(42).choice(len(r),num,replace=False)]
    A,D,vals,Z,grids=trial_data(name,r)
    sel=np.where(vals<0)[0][:24]
    print('retained',len(sel),'of',len(r),flush=True)
    for l in [1,2]:
        for eta in (.002,.006,.02,.05):
            run(A[sel],D[sel],Z[:,sel],grids[sel],eta=eta,l=l,maxiter=22,ng=60)
