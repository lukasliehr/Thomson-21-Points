# mixed cubic bound |C(u)| <= c |u| u'Hu on the 57 directions complementary to the soft modes, normal components included (exploration)
from v2 import *
fd=lambda t:((2-2*t)**-1.5,3*(2-2*t)**-2.5,15*(2-2*t)**-3.5)
def setup(Xc,S,Kn):
    t=(Xc@Xc.T)[I,J]; f1,f2,f3=fd(t); L=np.zeros((210,63))
    for e,(i,j) in enumerate(zip(I,J)): L[e,3*i:3*i+3]=Xc[j]; L[e,3*j:3*j+3]=Xc[i]
    nu=np.zeros(n); np.add.at(nu,I,f1*t); np.add.at(nu,J,f1*t); A=np.zeros((63,63)); N=np.zeros((21,63))
    for i in range(n): N[i,3*i:3*i+3]=Xc[i]
    for e,(i,j) in enumerate(zip(I,J)):
        for a in range(3): A[3*i+a,3*j+a]+=f1[e]; A[3*j+a,3*i+a]+=f1[e]
    H=L.T*f2@L+A-np.diag(np.repeat(nu,3))+Kn*N.T@N
    rotZ=np.array([np.cross(np.eye(3)[a],Z).ravel() for a in range(3)]).T; Q=np.linalg.svd(np.hstack((rotZ,S)).T)[2][6:].T   # 57-dim complement, orthonormal
    Hq=Q.T@H@Q; w,V=np.linalg.eigh(Hq); return t,f1,f2,f3,L,N,Q@V,w
def cubic(B,L,N,f2,f3,Kn):
    """symmetric tensor of sum f2 l (ui.uj) + f3/6 l^3 + Kn/2 sum n_i |u_i|^2 in the basis B (63 x r)"""
    Bs=B.reshape(n,3,-1); K=np.einsum('eap,eaq->epq',Bs[I],Bs[J]); K=(K+K.transpose(0,2,1))/2; Lb=L@B; Nb=N@B; P=np.einsum('iap,iaq->ipq',Bs,Bs)
    c=np.einsum('ek,epq->kpq',f2[:,None]*Lb,K)+np.einsum('ek,ep,eq->kpq',f3[:,None]/6*Lb,Lb,Lb)+.5*Kn*np.einsum('ik,ipq->kpq',Nb,P); return (c+c.transpose(1,0,2)+c.transpose(2,1,0))/3
if __name__=='__main__':
    K=np.load('floor.npz')['K']; S=B[:,:3]
    for y in ([0,0,0],[-.152,.208,-.02],[.3,0,0],[0,.3,0],[0,.4,0],[-.25,.35,-.03]):
        y=np.array(y,float); e,v=floor(y,(mono(y)@K)[0]); X,r=chart(np.r_[y,v]); out=[]
        for Kn in (10.,20.,40.,80.):
            t,f1,f2,f3,L,N,Bv,w=setup(X,S,Kn)
            if w[0]<=0: out.append('K%.0f: min eig %.2f'%(Kn,w[0])); continue
            C=cubic(Bv,L,N,f2,f3,Kn); R=C/np.sqrt(w)[None,:,None]/np.sqrt(w)[None,None,:]   # slices M_k in H-normalised form, k Euclidean
            flat=np.sqrt(np.linalg.eigvalsh(np.einsum('kpq,krq->pr',R,R))[-1]); rng=np.random.default_rng(0); best=0
            for _ in range(20):   # lower estimate of the true constant
                u=rng.normal(size=57)/np.sqrt(w)
                for _ in range(100):
                    q=np.einsum('kpq,p,q->k',C,u,u); val=u@q/(np.linalg.norm(u)*(u@(w*u))); g_=3*q/(u@q)-u/(u@u)-2*w*u/(u@(w*u)); u=u/np.linalg.norm(u)+.02*g_/np.linalg.norm(g_)*1.
                    best=max(best,abs(val))
            out.append('K%.0f: min eig %.2f flattening c %.2f true>=%.2f'%(Kn,w[0],flat,best))
        print('y',np.round(y,2),'e %.5f'%e,' | '.join(out),flush=True)
