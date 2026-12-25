# Is the energy convex in the 36 stiff coordinates on fibres {w'H_vv w/2 <= m} around the valley floor?  (exploration)
from v2 import *
def hessc(c,h=1e-5):
    G=np.zeros((39,39))
    for k in range(39): d=np.zeros(39); d[k]=h; G[k]=(EG(c+d)[1]-EG(c-d)[1])/(2*h)
    return (G+G.T)/2
if __name__!="__main__": sys.argv=["x","1",".005","0",".01"]
rng=np.random.default_rng(int(sys.argv[1])); m=float(sys.argv[2]); bud=float(sys.argv[3]); emax=float(sys.argv[4]); K=np.load('floor.npz')['K']; t0=time.time(); worst=[]; cnt=0
while time.time()-t0<bud:
    y=rng.normal(size=3); y*=rng.uniform(0,.5)/np.linalg.norm(y); e,v=floor(y,(mono(y)@K)[0])
    if e>emax or np.linalg.norm(v)>.45: continue
    cnt+=1; H0=hessc(np.r_[y,v])[3:,3:]; w,Q=np.linalg.eigh(H0); R=Q/np.sqrt(w)   # w-coordinates: v = v0 + R s, |s|^2<=2m
    f=lambda s:(lambda A:np.linalg.eigh(A))(R.T@hessc(np.r_[y,v+R@s])[3:,3:]@R)
    best=1.
    for tr in range(3):
        s=rng.normal(size=36); s*=np.sqrt(2*m)/np.linalg.norm(s)
        for it in range(8):   # ascent on the third derivative along the current worst eigenvector
            lam,U=f(s); u=U[:,0]; best=min(best,lam[0]); h=1e-4
            # gradient of u'H(v)u in s by differentiating the gradient along u twice
            g=np.array(EG(np.r_[y,v+R@(s+h*u)])[1][3:]+EG(np.r_[y,v+R@(s-h*u)])[1][3:]-2*EG(np.r_[y,v+R@s])[1][3:])/h**2; g=R.T@g; s2=-g*np.sqrt(2*m)/np.linalg.norm(g)
            if np.linalg.norm(s2-s)<1e-3: break
            s=s2
    worst.append((best,e,np.linalg.norm(y),w[0]))
if worst: worst.sort(); print('m %.3f fibres %d; smallest relative curvature'%(m,cnt),[(round(a,3),'e %.4f'%b,'|y| %.2f'%c,'mu %.2f'%d) for a,b,c,d in worst[:6]],'median %.3f'%np.median([a[0] for a in worst]),flush=True)
