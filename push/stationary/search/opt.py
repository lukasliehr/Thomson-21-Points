from lmi import *
def inverse(gy,gc):
    def sub(v):return (v-V.T@((eig/(eig+gc))[:,None]*(V@v)))/gc
    R=sub(Kyc.T*.5)
    T=np.linalg.inv(Kyy+gy*np.eye(s*3)-Kyc@R*.5)
    def mv(U):
        a,b=U[:s*3],U[s*3:]
        c=T@(a-R.T@b)
        d=sub(b)-R@c
        return np.vstack((c,d))
    return mv
def projected(K,full=False):
    a=K.reshape(-1,s,s)
    if not full:return ((a-a.transpose(0,2,1))*.5).reshape(-1,s)
    art=K.reshape(-1,s,s).copy()
    art[:3]-=sym(art[:3])
    t=art[3:]
    v=np.sqrt(lam)
    d=sym(t)/v[:,None,None]
    d=(d+d.transpose(1,2,0)+d.transpose(2,0,1))
    w=1/lam
    d=d/(w[:,None,None]+w[None,:,None]+w[None,None,:])
    t-=d/v[:,None,None]
    return art.reshape(-1,s)
def run(gy,gc,eta=2.5,count=80,K=None,full=False):
    if K is None:K=np.vstack((Ky,Kc))*.5
    mv=inverse(gy,gc)
    acc=np.zeros_like(K)
    for it in range(count):
        mu=.12*(1-it/count)**2+.001
        Y=K+acc
        W=mv(Y)
        vals,U=np.linalg.eigh(Y.T@W)
        t=np.exp((vals-vals[-1])/mu)
        step=projected((W@U*t)@U.T,full)
        acc=.82*acc-eta*step*min(1,mu*45)
        K=K+acc
    return np.linalg.eigvalsh(K.T@mv(K))[-1],K
