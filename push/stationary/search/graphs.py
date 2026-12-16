from base import *
from scipy.optimize import minimize
def decode(path):
 A=np.zeros((len(path),21,21),dtype=np.int8)
 bits=np.array([list(x.encode())[1:] for x in path],dtype='u1')-63
 A[:,*np.tril_indices(21,-1)]=np.unpackbits(bits[:,:,None],axis=-1)[:,:,2:].reshape(len(path),-1)
 return A+A.transpose(0,2,1)
data=Path('../../hinges/after.g6').read_text().splitlines();graphs=decode(data)
def vector(v):return v/np.linalg.norm(v,axis=1)[:,None]
def init(A):
 L=np.diag(A.sum(1))-A
 return vector(np.linalg.eigh(L)[1][:,1:4])
def constrain(A,margin=0):
 edge=A[i,j]
 common=(A@A)[i,j]
 lo=np.where(edge,.44+margin,-1)
 hi=np.where(edge,.7915,np.where(common,.44-margin,.11))
 return lo,hi
def value(U):
 return ((2-2*(U@U.T)[i,j])**(-.5)).sum()
def solution(A,w=100,margin=0):
 lo,hi=constrain(A,margin)
 def eval(x):
    Y=x.reshape(n,3)
    r=np.linalg.norm(Y,axis=1)[:,None]
    Y=Y/r
    C=Y@Y.T
    t=C[i,j]
    f=1/np.sqrt(2-2*t)
    d=np.minimum(t-lo,0)+np.maximum(t-hi,0)
    K=np.zeros((n,n)); K[i,j]=f**3+w*d;K+=K.T
    grad=(K@Y-(K*C).sum(axis=1)[:,None]*Y)/r
    return f.sum()+.5*w*(d@d),grad.ravel()
 sol=minimize(eval,init(A).ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=1200,ftol=1e-14,maxcor=45))
 y=vector(sol.x.reshape(n,3))
 t=(y@y.T)[i,j]
 return y,sol.fun,max(max(t-hi),max(lo-t))
