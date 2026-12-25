"""tube2 with norm bounds for the fourth-order terms on the combined space; breakdown of the contributions"""
from tube2 import *
def quartic(C,h,om,s=.7):
    """constants of the fourth-order terms on the combined normalised space X=(s*eta, x): returns function r -> bound"""
    f1,f2,f3=C['f']; t=C['t']; hv=np.r_[np.full(3,h),np.full(3,om)]; Bs=C['Bs']; Ts=np.hstack((Bs[:,:6]/s,Bs[:,6:])); L=C['L']; X=C['X']; LT=L@Ts; R=Ts.reshape(n,3,-1); P2=np.einsum('iap,iaq->ipq',R,R,optimize=True)
    n1=np.linalg.eigvalsh((LT.T*f2)@LT)[-1]; a=np.einsum('eap,ea->ep',R[I],X[J]); b=np.einsum('eap,ea->ep',R[J],X[I]); n3=np.linalg.eigvalsh((a.T*f2)@a+(b.T*f2)@b)[-1]; n1p=np.linalg.eigvalsh((a.T*f1)@a+(b.T*f1)@b)[-1]
    ux=np.sqrt(np.array([np.linalg.eigvalsh(P2[i])[-1] for i in range(n)])); deg=np.zeros(n); w=f1*np.abs(t); np.add.at(deg,I,w); np.add.at(deg,J,w); W=np.zeros((n,n)); W[I,J]=w; W+=W.T
    nw=np.linalg.eigvalsh(np.einsum('i,ipq->pq',deg,P2))[-1]; qx=(1+np.abs(t))/2*(ux[I]**2+ux[J]**2); qk=C['qx']; hs=s*np.linalg.norm(hv)
    def f(r):
        rh=np.sqrt(r*r+hs*hs); P_=ux.max()*rh; Q=np.minimum(qx,np.maximum(qk,0)+ (qx-qk).clip(0)*0+qx*0+qk*0+1e9*0+qx)*rh*rh; Q=np.minimum(qx*rh*rh,(np.sqrt(np.maximum(qk,0))*r+np.sqrt(qx)*hs)**2)   # sup of |q_e|
        th=np.linalg.eigvalsh((LT.T*(f3*Q))@LT)[-1]                                       # f3/2 l^2 |q|
        T1=th*rh*rh/2; T2=rh*rh*P_**2*np.sqrt(n1*n3/2)                                   # f2 l c3 with |c3|<=P^2(|p_i.x_j|+|x_i.p_j|)/2
        T3=nw*rh*rh*P_**2*(1/8+1/7)                                                        # f1 c4
        c3b=np.linalg.eigvalsh((LT.T*(f3*P_**3))@LT)[-1]*rh*rh/2                           # f3/2 l^2 c3 , |c3|<=P^3
        T5=np.max(f3/6*Q)*0+np.sum(f3/6*Q**3)*0+ (np.max(f3*Q/3-0*f2))*0
        # f3/2 l q^2 - f2/2 q^2 and f3/6 q^3 are absorbed by f2 q^2/2 when f3(|l|/2+|q|/6)<=f2/2
        lmax=np.linalg.norm(LT,axis=1)*rh; exc=np.maximum(0,f3*(lmax/2+Q/6)-f2/2); T6=np.max(exc*Q)*np.linalg.eigvalsh(np.einsum('i,ipq->pq',np.full(n,1.)*20/2,P2))[-1]*rh*rh
        return T1,T2,T3,c3b,T6
    return f
def cell3(y,v0=None):
    C=cell(y,v0)
    if not C['ok']: return C
    X=C['X']; M=frames(X); L=np.zeros((210,63))
    for k,(i,j) in enumerate(zip(I,J)): L[k,3*i:3*i+3]=X[j]; L[k,3*j:3*j+3]=X[i]
    C['L']=L; C['Bs']=C['Bs_']; return C
def bound3(C,h,rho,om=.004,grid=16,show=False):
    hv=np.r_[np.full(3,h),np.full(3,om)]; q4=quartic(C,h,om); base=C['e']-np.abs(C['g'])@hv-sum(max(0,-C['a'][k,k])*hv[k]**2/2 for k in range(6))-sum(abs(C['a'][k,l])*hv[k]*hv[l] for k in range(6) for l in range(k))
    s1=C['sm']@hv; s2=hv@C['chhx']@hv; s3=np.einsum('kpq,k,p,q->',C['chhh'],hv,hv,hv); out=[]
    for r in np.linspace(0,rho,grid):
        T_=q4(r); out.append((r,base-C['gx']*r+r*r/2-C['cxxx']*r**3-s1*r*r-s2*r-s3-sum(T_)))
    if show: print('   r=%.2f: r^2/2 %.4f cubic %.4f small*x^2 %.4f small^2*x %.4f small^3 %.5f | quartic %s | base loss %.5f'%(r,r*r/2,C['cxxx']*r**3,s1*r*r,s2*r,s3,' '.join('%.4f'%v for v in T_),base-C['e']))
    return out
if __name__=='__main__':
    K=np.load('floor.npz')['K']
    for y in ([0.02,.02,.02],[-.152,.208,-.02],[.2,.0,0],[0,.3,0],[-.25,.35,-.03]):
        y=np.array(y,float); C=cell3(y,(mono(y)@K)[0]); print('y',y,'floor %.5f mu %.2f'%(C['e'],C['mu']))
        for h,rho in ((.02,.1),(.02,.2)): B_=bound3(C,h,rho,show=True); print('   h',h,'min bound %.5f at r=%.2f'%min((v,r) for r,v in B_))
