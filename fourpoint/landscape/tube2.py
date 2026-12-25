"""Tube theorem prototype in tangent coordinates (floating point).  Y = unit(X_c + p), p_i tangent at x_i, y_i = p_i + sqrt(1-|p_i|^2) x_i.
p = V eta + T x : eta = 3 soft + 3 rotation parameters (small), x = 36 stiff coordinates normalised by the Hessian at X_c.
delta_e = l + q + c3 + c4 with l=p_i.x_j+x_i.p_j, q=p_i.p_j-t(|p_i|^2+|p_j|^2)/2, c3=-(|p_j|^2 p_i.x_j+|p_i|^2 x_i.p_j)/2, c4 = O(p^4)."""
from v2 import *
fd=lambda t:((2-2*t)**-1.5,3*(2-2*t)**-2.5,15*(2-2*t)**-3.5); Sf=B[:,:3]; rotZ=np.array([np.cross(np.eye(3)[a],Z).ravel() for a in range(3)]).T; rotZ/=np.linalg.norm(rotZ,axis=0); U0=167.6416224-E0
def frames(X):
    M=np.zeros((63,42))
    for i in range(n): M[3*i:3*i+3,2*i:2*i+2]=np.linalg.svd(X[i][None])[2][1:].T
    return M
def cell(y,v0=None):
    e,v=floor(y,v0); X,r=chart(np.r_[y,v]); t=(X@X.T)[I,J]; f1,f2,f3=fd(t); L=np.zeros((210,63)); nu=np.zeros(n); W=np.zeros((n,n)); W[I,J]=f1; W+=W.T
    for k,(i,j) in enumerate(zip(I,J)): L[k,3*i:3*i+3]=X[j]; L[k,3*j:3*j+3]=X[i]
    np.add.at(nu,I,f1*t); np.add.at(nu,J,f1*t); M=frames(X); H=M.T@((L.T*f2)@L+np.kron(W-np.diag(nu),np.eye(3)))@M
    C=np.hstack((M.T@Sf,M.T@rotZ)); Qs=np.linalg.svd(C.T)[2][6:].T; w,V=np.linalg.eigh(Qs.T@H@Qs)
    if w[0]<=.02: return dict(e=e,ok=False,mu=w[0],v=v)
    T=Qs@V/np.sqrt(w); S0=np.linalg.pinv(C.T); Vc=S0-T@(T.T@(H@S0)); G=M.T@(L.T@f1); Bs=M@np.hstack((Vc,T)); m=Bs.shape[1]; R=Bs.reshape(n,3,m); Lb=L@Bs
    Pi=np.einsum('iap,iaq->ipq',R,R,optimize=True); Kp=np.einsum('eap,eaq->epq',R[I],R[J],optimize=True); Kp=(Kp+Kp.transpose(0,2,1))/2-t[:,None,None]*(Pi[I]+Pi[J])/2
    pj=np.einsum('eap,ea->ep',R[I],X[J]); pi_=np.einsum('eap,ea->ep',R[J],X[I])        # p_i.x_j , x_i.p_j
    c=((f2[:,None]*Lb).T@Kp.reshape(210,-1)).reshape(m,m,m)+np.einsum('ek,ep,eq->kpq',f3[:,None]/6*Lb,Lb,Lb,optimize=True)-.5*((f1[:,None]*pj).T@Pi[J].reshape(210,-1)+(f1[:,None]*pi_).T@Pi[I].reshape(210,-1)).reshape(m,m,m)
    c=(c+c.transpose(1,0,2)+c.transpose(2,1,0))/3; cx=c[6:,6:,6:]; cxxx=np.sqrt(np.linalg.eigvalsh(np.einsum('kpq,krq->pr',cx,cx,optimize=True))[-1]); sm=[3*np.abs(np.linalg.eigvalsh(c[a,6:,6:])).max() for a in range(6)]
    return dict(Bs_=Bs,e=e,ok=True,mu=w[0],v=v,X=X,g=G@Vc,gx=np.linalg.norm(G@T),a=Vc.T@H@Vc,cxxx=cxxx,sm=np.array(sm),chhx=3*np.linalg.norm(c[:6,:6,6:],axis=2),chhh=np.abs(c[:6,:6,:6]),Lh=np.abs(Lb[:,:6]),Lx=np.linalg.norm(Lb[:,6:],axis=1),uh=np.linalg.norm(R[:,:,:6],axis=1),ux=np.array([np.linalg.norm(R[i,:,6:],2) for i in range(n)]),
        qx=np.array([np.abs(np.linalg.eigvalsh(k)).max() for k in Kp[:,6:,6:]]),f=(f1,f2,f3),t=t,LT=Lb[:,6:],dZ=np.linalg.norm(X-Z),nV=np.linalg.norm(M@Vc[:,:3],2),pT=np.linalg.norm(M@T,2))
def bound(C,h,rho,om=.004,grid=16):
    """list of (r, lower bound) for |eta_soft|<=h componentwise, |eta_rot|<=om, |x|=r"""
    hv=np.r_[np.full(3,h),np.full(3,om)]; f1,f2,f3=C['f']; t=C['t']; out=[]; lh=C['Lh']@hv; uh=C['uh']@hv
    base=C['e']-np.abs(C['g'])@hv-sum(max(0,-C['a'][k,k])*hv[k]**2/2 for k in range(6))-sum(abs(C['a'][k,l])*hv[k]*hv[l] for k in range(6) for l in range(k))
    s1=C['sm']@hv; s2=hv@C['chhx']@hv; s3=np.einsum('kpq,k,p,q->',C['chhh'],hv,hv,hv)
    for r in np.linspace(0,rho,grid):
        u=uh+C['ux']*r; ui,uj=u[I],u[J]; l=lh+C['Lx']*r; q=C['qx']*r*r+(ui*uj+np.abs(t)*(ui**2+uj**2)/2-(C['ux'][I]*C['ux'][J]+np.abs(t)*(C['ux'][I]**2+C['ux'][J]**2)/2)*r*r); q=np.maximum(q,C['qx']*r*r)
        c3=(uj**2*ui+ui**2*uj)/2; c4=np.abs(t)*(ui**2*uj**2/4+(ui**4+uj**4)/7)
        th=np.linalg.eigvalsh((C['LT'].T*(f3*q))@C['LT'])[-1]; l2h=lh**2+2*lh*C['Lx']*r
        rest=np.sum(f1*c4+f2*l*(c3+c4)+f3/2*l2h*q+np.maximum(0,f3/2*l-f2/2)*q*q+f3/2*l*l*c3+f3/6*q**3)
        out.append((r,base-C['gx']*r+r*r/2-C['cxxx']*r**3-s1*r*r-s2*r-s3-th*r*r/2-rest))
    return out
if __name__=='__main__':
    h,rho=float(sys.argv[1]),float(sys.argv[2]); part,parts=map(int,sys.argv[3].split('/')); ym=float(sys.argv[4]); ecut=float(sys.argv[5]); K=np.load('floor.npz')['K']; ax=np.arange(h,ym,2*h); t0=time.time(); st=[]
    pts=[(a,b,c) for a in ax for b in np.r_[-ax[::-1],ax] for c in np.r_[-ax[::-1],ax] if a*a+b*b+c*c<ym*ym]; rng=np.random.default_rng(0); rng.shuffle(pts); total=len(pts); pts=pts[part::parts]; bad=[]; done=0; high=0
    for y in pts:
        if time.time()-t0>50: break
        y=np.array(y); C=cell(y,(mono(y)@K)[0] if np.linalg.norm(y)<.5 else None); done+=1
        if C['e']>ecut: high+=1; continue
        if not C['ok']: bad.append((C['e'],np.linalg.norm(y),C['mu'])); continue
        B_=bound(C,h,rho); rz=max(0,.24499-C['dZ']-C['nV']*h*np.sqrt(3))/C['pT']; v=[q for r,q in B_ if r>=rz-1e-12]; st.append((min(v) if v else 9,C['e'],np.linalg.norm(y),C['mu'],C['cxxx']*rho,B_[0][1]-C['e'],C['gx']))
    st.sort(); print('h %.3f rho %.2f (stiff energy %.3f), %d cells in all; sampled %d, floor above %.3f: %d, not convex %d'%(h,rho,rho**2/2,total,done,ecut,high,len(bad)),'| failing:',sum(1 for s in st if s[0]<U0),'of',len(st),'| worst (bound, floor, |y|, mu, cubic ratio, cell loss, gx)',[tuple(float(round(q,4)) for q in s) for s in st[:4]],flush=True)
