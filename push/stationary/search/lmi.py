from polys import *
import scipy.linalg as la
def from2(A):return np.block([[A[tuple(a+b for a,b in zip(i,j))] *(.5 if i!=j else 1) for i in inds(1)] for j in inds(1)])
Ky=stack(A2,1).reshape(-1,s)
Kc=L0.reshape(-1,s)
Kyy=from2(A2)
Kyc=stack(A3,1).reshape(-1,s*s)
Sh=np.sqrt(b)[:,None]
AT=np.vstack((Sh*Qm,Sh*Xm))
W=np.linalg.cholesky(AT@AT.T)
V=la.solve_triangular(W,AT,lower=True)
O=(W.T@np.kron(np.array([[0,1.5],[1.5,1.]]),np.eye(p))@W)
eig,N=np.linalg.eigh(O);V=N.T@V
