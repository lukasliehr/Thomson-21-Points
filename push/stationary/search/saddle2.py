from graphs import *
def dynamics(y):
 U1=np.einsum('ij,ijk->ik',y,D)
 W1=np.cross(y[:,:,None],D,axis=1).sum(axis=0)
 N=null_space(np.vstack((U1,W1)))
 aa=(y@y.T)[i,j];bb=1/np.sqrt(2-2*aa)
 LL=(y[i,None]@D[j]+y[j,None]@D[i])[:,0]
 QQ=D.transpose(0,2,1)[i]@D[j]
 QQ=(QQ+QQ.transpose(0,2,1)-aa[:,None,None]*(F[i]+F[j]))/2
 g=N.T@LL.T@(bb**3)
 T0=np.einsum('p,pij->ij',bb**3,QQ)+1.5*(LL.T*bb**5)@LL
 return N,g,N.T@T0@N
def newton(y):
 for _ in range(10):
    N,g,T0=dynamics(y)
    if np.linalg.norm(g)<1e-10:break
    z=.5*N@np.linalg.solve(T0,g)
    if np.linalg.norm(z)>.2:z*=.2/np.linalg.norm(z)
    y=vector(y-z.reshape(n,3))
 return y
