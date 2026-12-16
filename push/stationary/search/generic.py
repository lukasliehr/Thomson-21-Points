from graphs import *
from scipy.linalg import eigh
def mode_data(X,A,k=5.5,projected=True,wn=None):
 a=(X@X.T)[i,j]; b=1/np.sqrt(2-2*a)
 lo,hi=constrain(A)
 if wn is None:wn=1000*(np.minimum(a-lo,0)+np.maximum(a-hi,0))
 threshold=np.where(wn<0,lo,hi)
 En=b.sum()+(wn@(a-threshold))
 U=np.einsum('ij,ijk->ik',X,D)
 W=np.cross(X[:,:,None],D,axis=1).sum(axis=0)
 J=I-U.T@U; N=null_space(np.vstack((U,W)))
 L=(X[i,None]@D[j]+X[j,None]@D[i])[:,0]
 Q=D.transpose(0,2,1)[i]@D[j]
 Q1=(Q+Q.transpose(0,2,1))/2
 Q=Q1-a[:,None,None]*(F[i]+F[j])/2
 G=J@(L.T@(b**3+wn))
 A=np.einsum('p,pij->ij',b**3+wn,Q)
 H=A+1.5*(L.T*b**5)@L
 e,V=np.linalg.eigh(N.T@H@N); V=N@V
 M=np.hstack((V,U.T))
 if not projected:
    A=H; Q=Q1; TJ=L*b[:,None]**2
 else:TJ=(L@J)*b[:,None]**2
 BF=k*U-U@A@J
 Kr=U@A@U.T+k*np.eye(n)
 B=Q*b[:,None,None]**2
 # use basic C3 augmented vs k
 def P(w):
    lam=np.r_[e+w,np.full(n,k+w)]
    if min(lam)<1e-8:return None
    Z=M/np.sqrt(lam)
    T=(Z.T@TJ.T*b)@flat(Z.T@B@Z)*3+(Z.T@BF.T)@flat(Z.T@F@Z)+(Z.T@TJ.T*b)@flat(outer(TJ@Z,TJ@Z))*2.5
    T=T.reshape(60,60,60)
    S3=T+T.transpose(1,2,0)+T.transpose(2,0,1)
    ws=1/lam
    H3=(ws*np.sqrt(lam))[:,None,None]*S3/(ws[:,None,None]+ws[None,:,None]+ws[None,None,:])
    xm=np.max(np.linalg.norm(TJ@M,axis=1))
    coef=flat(M.T@B@Z)*np.sqrt(b)[:,None]
    return lam,Z,H3,xm,coef
 return En,np.linalg.norm(G),e,Kr,P
