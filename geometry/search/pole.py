"""Find a covering certificate. Numerical search only."""
import numpy as np, dense, sys
from numpy.polynomial.chebyshev import chebvander
from numpy.polynomial.legendre import legvander
from itertools import product
from time import time
E=167.64162241
def fit(target=.76,mark=.70,top=3,K=9,iterations=20,L=15,force=7):
 z=b=.795
 nk=list(range(K+1,0,-1))
 blocks=[];off=2+force
 for n in nk:
  block=dense.Semidefinite(n,off)
  blocks.append(block)
  off=block.sl.stop
 def grid(k):
  q=np.cos(np.linspace(np.pi,0,k+1))
  y=np.sort(np.r_[(1+z)*(q+1)/2-1,mark])
  lo,hi=np.triu_indices(len(y))
  u,v=y[lo],y[hi]
  ok=u*v-np.sqrt((1-u*u)*(1-v*v))<=b
  return np.stack((np.repeat(u[ok],k+1),np.repeat(v[ok],k+1),np.tile(q,ok.sum())),axis=1)
 def rows(p,x=None):
  u,v,c=p.T
  U=1-u*u;V=1-v*v
  dg=np.sqrt(np.maximum(0,U*V))
  t=u*v-dg+(1+c)*.5*(dg+np.minimum(dg,b-u*v))
  f=1/np.sqrt(2-2*t)
  B=chebvander(2*(u+1)/(z+1)-1,max(force,K));C=chebvander(2*(v+1)/(z+1)-1,max(force,K))
  a=np.zeros((len(u),off+L if x is None else 0))
  D=-((v-t*u)[:,None]*B[:,:force]+(u-t*v)[:,None]*C[:,:force])*(f**3)[:,None]
  W=(2-2*u)**-.5;T=(2-2*v)**-.5
  D-=(B[:,:force]*((1+u)*W)[:,None]+C[:,:force]*((1+v)*T)[:,None])/38
  f=f+(W+T)/19
  mult=top*(target-mark)/190-(np.maximum(0,u-mark)+np.maximum(0,v-mark))/19
  Z=-2*(legvander(t,L)[:,1:]+1/19)
  if x is None:
   a[:,0]=-1;a[:,1:force+1]=D;a[:,off:]=Z;a[:,force+1]=mult
  else:s=f-x[0]+x[force+1]*mult+D@x[1:force+1]+Z@x[off:]
  q0=np.ones(len(u));q1=t-u*v
  for k,block in enumerate(blocks):
   I,J,h=block.i,block.j,block.v
   if x is None:
    a[:,block.sl]=-((B[:,I]*C[:,J]+B[:,J]*C[:,I])*q0[:,None]+(1/19)*((U**k)[:,None]*B[:,I]*B[:,J]+(V**k)[:,None]*C[:,I]*C[:,J]))*h
   else:
    M=block.mat(x[block.sl])
    H=B[:,:block.n];T=C[:,:block.n]
    s-=(H@M*(2*q0[:,None]*T+(1/19)*(U**k)[:,None]*H)).sum(1)+(1/19)*V**k*(T@M*T).sum(1)
   q0,q1=q1,2*(t-u*v)*q1-U*V*q0
  if x is None:return a,f
  s[u*v-dg>b+1.e-10]=100
  return s
 def mine(x):
  d=grid(36)
  s=rows(d,x)
  ids=np.argsort(s)[:450]
  ids=np.r_[ids,np.flatnonzero(s.reshape((-1,37)).min(1)<1e-4)*37+s.reshape((-1,37))[s.reshape((-1,37)).min(1)<1e-4].argmin(1)]
  d=d[ids]
  lo=np.array([-1.,-1.,-1.]);hi=np.array([z,z,1.])
  for step in (0.03,.015,.007,.003,.001,.0005,.0002,.0001,.00004,.000015):
   tmp=d[:,None,:]+np.vstack([np.eye(3),-np.eye(3),np.zeros((1,3))])[None,:,:]*step
   tmp=np.clip(tmp,lo,hi)
   ids=rows(tmp.reshape((-1,3)),x).reshape((-1,7)).argmin(1)
   d=tmp[np.arange(len(tmp)),ids]
  d[:,:2].sort(axis=1)
  d=np.unique(d,axis=0)
  from angular import probe
  d=np.vstack((d,probe(rows,x,z,b,mark)))
  return d,rows(d,x)
 start=time()
 base=grid(K+1)
 p=grid(K+5)
 for j in range(iterations):
  A,r=rows(p)
  x,y,nst,gap,err,dual=dense.solve(A,r,nk,L,tol=max(1e-10,1e-7*0.18**j))
  q,s=mine(x)
  print(target,mark,K,j,round(x[force+1],6),len(p),round(time()-start,1),'bound',round(x[0]*190-E,8),'dual',round(dual*190-E,8),'estimate',round((x[0]+s.min())*190-E,8),'err',err,'q',q[s.argmin()],flush=True)
  np.savez('pole'+str(target)+'_'+str(mark)+'_'+str(K)+'.npz',x=x,K=K,z=z,b=b,L=L,force=force)
  if j>5 and dual*190-E<-.001 or s.min()>-5e-8: break
  keep=y>1e-8
  p=np.unique(np.vstack([base,p[keep],q[s<min(-1e-9,.005*s.min())]]).round(11),axis=0)
if __name__=='__main__':fit(float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
