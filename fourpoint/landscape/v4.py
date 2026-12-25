# Feasibility of a tube theorem: around valley points X_c, bound the cubic and higher terms of the energy on {stiff energy <= m} by matrix norms (exploration, floating point).
# U=Y-X_c (63 coordinates), t_e-t_e^c = l_e(U)+u_i.u_j exactly.  E >= sum of cubic Taylor minorants in t.
from v2 import *
fd=lambda t:((2-2*t)**-1.5,3*(2-2*t)**-2.5,15*(2-2*t)**-3.5)
def analyse(Xc,m,soft):
    """soft: 63x3 matrix of directions treated separately (tangent, horizontal)"""
    t=(Xc@Xc.T)[I,J]; f1,f2,f3=fd(t); L=np.zeros((210,63))
    for e,(i,j) in enumerate(zip(I,J)): L[e,3*i:3*i+3]=Xc[j]; L[e,3*j:3*j+3]=Xc[i]
    # Lagrangian Hessian on tangent space: normal parts enter through |u|^2/2
    nu=np.zeros(n); np.add.at(nu,I,f1*t); np.add.at(nu,J,f1*t)       # sum_j f' t_ij = coefficient of the normal displacement
    B3=np.zeros((63,42)); 
    for i in range(n): B3[3*i:3*i+3,2*i:2*i+2]=np.linalg.svd(Xc[i][None])[2][1:].T
    A=np.zeros((63,63))
    for e,(i,j) in enumerate(zip(I,J)): 
        for a in range(3): A[3*i+a,3*j+a]+=f1[e]; A[3*j+a,3*i+a]+=f1[e]
    H=B3.T@(L.T*f2@L+A-np.diag(np.repeat(nu,3)))@B3; g=B3.T@(L.T@f1)
    rot=np.array([np.cross(np.eye(3)[a],Xc).ravel() for a in range(3)]).T; C=np.hstack((B3.T@rot,B3.T@soft)); Q=np.linalg.svd(C.T)[2][6:].T   # stiff space (36)
    Hs=Q.T@H@Q; w,V=np.linalg.eigh(Hs); T=B3@Q@V/np.sqrt(w); s=np.sqrt(2*m)   # normalised stiff coordinates: energy |x|^2/2
    Lt=L@T; lam=s*np.linalg.norm(Lt,axis=1)                                  # max |l_e| on the tube
    # cubic tensor: sum_e [ f2 l_e (u_i.u_j) + f3/6 l_e^3 ]  -> matrices M_k (coefficient of x_k), symmetrised
    Ts=T.reshape(n,3,36); Kij=np.einsum('eap,eaq->epq',Ts[I],Ts[J]); Kij=(Kij+Kij.transpose(0,2,1))/2
    # normal components: u_i = tangential - x_i|u_i|^2/2 : first order in l_e gives the extra cubic term f2 * l_e(tangential)*(-t_e(|u_i|^2+|u_j|^2)/2)
    N=np.einsum('iap,iaq->ipq',Ts,Ts); Kij=Kij-t[:,None,None]*(N[I]+N[J])/2
    cub=np.einsum('ek,epq->kpq',f2[:,None]*Lt,Kij)+np.einsum('ek,ep,eq->kpq',f3[:,None]/6*Lt,Lt,Lt); sy=(cub+cub.transpose(1,0,2)+cub.transpose(2,1,0))/3
    flat=np.sqrt(np.linalg.eigvalsh(np.einsum('kpq,krq->pr',sy,sy))[-1])      # |T(x,x,x)| <= flat |x|^3
    # true maximum of the cubic form (power iterations)
    best=0; rng=np.random.default_rng(0)
    for _ in range(30):
        x=rng.normal(size=36); x/=np.linalg.norm(x)
        for _ in range(60): y=np.einsum('kpq,p,q->k',sy,x,x); x=y/np.linalg.norm(y)
        best=max(best,np.einsum('kpq,k,p,q->',sy,x,x,x))
    return w,np.linalg.norm(Q.T@g),flat*s,best*s,lam.max(),e
if __name__=='__main__':
    K=np.load('floor.npz')['K']; rng=np.random.default_rng(0)
    for y in ([0,0,0],[.0535,0,0],[-.152,.208,-.02],[-.1,.14,-.01],[.2,0,0],[.3,0,0],[0,.2,0],[0,.3,0],[0,.4,0],[0,.25,.25],[.2,.2,0],[-.2,.28,-.03]):
        y=np.array(y,float); e,v=floor(y,(mono(y)@K)[0]); X,r=chart(np.r_[y,v]); S=np.zeros((63,3))
        for k in range(3): d=np.zeros(39); d[k]=1e-6; S[:,k]=((chart(np.r_[y,v]+d)[0]-chart(np.r_[y,v]-d)[0])/2e-6).ravel()
        w,gn,fl,tr,lm,_=analyse(X,.005,S); print('y',np.round(y,3),'e %.5f'%e,'stiff eig',np.round(w[:4],2),'stiff force %.1e'%gn,'cubic/quadratic at energy .005: flattening bound %.2f, true %.2f (need <.5), max |l_e| %.3f'%(fl,tr,lm),flush=True)
