import numpy as np
from pathlib import Path
from scipy.linalg import null_space
import sys
n=21; m=63; s=57; p=210
def setup(name='reference',k=5.5):
 global X,Gram,U,W,J,I,A,Q,D,F,BF,AF,Kr,B,H,L,TJ,b,a,i,j,e,Y,M,lam,Z
 X=np.loadtxt(Path('../../local' if name=='reference' else ('../../bridge' if name=='saddle' else '.'))/(name+'.txt'))
 X/=np.linalg.norm(X,axis=1)[:,None]
 Gram=X@X.T
 I=np.eye(m)
 D=I.reshape(n,3,m); U=np.einsum('ij,ijk->ik',X,D)
 W=np.cross(X[:,:,None],D,axis=1).sum(axis=0)
 J=I-U.T@U; N=null_space(np.vstack((U,W)))
 i,j=np.triu_indices(n,1)
 a=Gram[i,j]; b=1/np.sqrt(2-2*a)
 L=(X[i,None]@D[j]+X[j,None]@D[i])[:,0]
 F=D.transpose(0,2,1)@D
 Q=D.transpose(0,2,1)[i]@D[j]
 Q=(Q+Q.transpose(0,2,1)-a[:,None,None]*(F[i]+F[j]))/2
 A=np.einsum('p,pij->ij',b**3,Q)
 TJ=(L@J)*b[:,None]**2
 AF=J@A@J+k*U.T@U
 BF=k*U-U@A@J
 Kr=k*np.eye(n)+U@A@U.T
 H=AF+1.5*(TJ.T*b)@TJ
 e,V=np.linalg.eigh(N.T@H@N)
 V=N@V
 if (TJ@V)[1,0]>0:V[:,0]*=-1
 Y=V[:,:3]
 M=np.hstack((V[:,3:],U.T))
 lam=np.r_[e[3:],np.full(n,k)]
 Z=M/np.sqrt(lam)
 B=Q*b[:,None,None]**2
def eps(v):return np.linalg.eigvalsh(v)[[0,-1]]
def norm(v):return np.linalg.norm(v,2)
def flat(x):return x.reshape(len(x),-1)
def sym(x):return (x+x.swapaxes(-1,-2))*.5
def outer(x,y):return x[:,:,None]*y[:,None,:]
def Cmat(v,t1,t2):
 return ((v.T@TJ.T*b)@flat(t1.T@B@t2)*3+(v.T@BF.T)@flat(t1.T@F@t2)+(v.T@TJ.T*b)@flat(outer(TJ@t1,TJ@t2))*2.5).reshape(v.shape[1],t1.shape[1],t2.shape[1])
def C(v,t1,t2):
 return (Cmat(v,t1,t2)+Cmat(t1,v,t2).transpose(1,0,2)+Cmat(t2,v,t1).transpose(1,2,0))/3
def arrays(k=5.5):
 global a1,a2,vY,h0,qy,Gy,qz,Dz,Dy,Grr,G0,H0,w,h2,Qm,Xm,P2,Rh,Rr,Rrad,Qz
 a1=TJ@Y; qy=Y.T@B@Y
 a2=qy+1.5*outer(a1,a1)
 Rrad=3*C(U.T,Y,Y)-k*(Y.T@F@Y)
 Rh=-.5*(flat(3*C(Z,Y,Y))-(U@Z).T@flat(Rrad))
 Rr=Z@Rh
 h0=TJ@Z
 Gy=2*Y.T@B@Z;Grr=2*Rr.T@B@Z
 Qz=Z.T@B@Z
 Qm=flat(M.T@B@Z)
 Xm=flat(outer(TJ@M,h0))
 Dy=Y.T@F@Z
 Dz=Z.T@F@Z
setup('second' if sys.argv[1:2]==['second'] else 'reference');arrays()
