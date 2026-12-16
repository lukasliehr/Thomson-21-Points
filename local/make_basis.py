"""Optional numerical helper. The verifier checks all input spanning and curvature claims."""
from pathlib import Path
import numpy as np
from scipy.linalg import null_space
base=Path(__file__).resolve().parent
X=np.loadtxt(base/'reference.txt')
X/=np.linalg.norm(X,axis=1)[:,None]
n=len(X); m=3*n; I=np.eye(m)
D=np.eye(m).reshape(n,3,m); U=np.einsum('ij,ijk->ik',X,D)
W=np.cross(X[:,:,None],D,axis=1).sum(axis=0)
J=I-U.T@U
N=null_space(np.vstack((U,W)))
i,j=np.triu_indices(n,1)
a=(X@X.T)[i,j]; b=1/np.sqrt(2-2*a)
L=(X[i,None]@D[j]+X[j,None]@D[i])[:,0]
F=D.transpose(0,2,1)@D
Q=D.transpose(0,2,1)[i]@D[j]
Q=(Q+Q.transpose(0,2,1)-a[:,None,None]*(F[i]+F[j]))/2
A=np.einsum('p,pij->ij',b**3,Q)
H=A+1.5*(L.T*b**5)@L
e,V=np.linalg.eigh(N.T@H@N)
V=N@V
T=L@V
if T[1,0]>0: V[:,0]*=-1
integers=np.rint(np.vstack((e,V))*10**15).astype(np.int64)
np.savetxt(base/'basis.txt',integers,fmt='%d')
