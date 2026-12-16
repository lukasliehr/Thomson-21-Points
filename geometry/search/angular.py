"""Extra constraints along the circular boundary. Used only in floating search."""
import numpy as np
from itertools import product
def probe(rows,x,z,b,mark=None):
 s=np.arccos(z); delta=np.arccos(b)
 def to_pair(q):
  a,c,r=q.T
  return np.stack((np.cos(a),np.cos(c),r),axis=-1)
 def score(q):
  a,c,r=q.T
  with np.errstate(divide="ignore",invalid="ignore"):y=rows(to_pair(q),x)
  y[(a+c>2*np.pi-delta+1e-11)]=-0.+100.
  return y
 def cut(a):
  t=np.linspace(s,np.pi,191)
  t=t[np.abs(t-a)>=delta-1e-10]
  return np.stack((np.full_like(t,a),t,np.ones_like(t)),axis=1)
 def fixed(a,sign=1):
  u=np.linspace(s,np.pi,111)
  v=np.linspace(-1,1,87)
  t,w=np.meshgrid(u,v)
  return np.stack([np.full_like(t.ravel(),a),t.ravel(),w.ravel()],axis=-1)
 A=np.linspace(s,np.pi,150)
 a,c=np.meshgrid(A,A)
 ok=(a>=c)
 a=a[ok];c=c[ok]
 G=np.stack((a,c,np.ones_like(a)),axis=1)
 H=G.copy();H[:,2]=-1
 t=np.linspace(s,np.pi-delta,414)
 j=np.linspace(np.pi-delta,np.pi,275)
 V=np.vstack([np.stack([t+delta,t,np.ones_like(t)],axis=1),np.stack([j,2*np.pi-delta-j,np.ones_like(j)],axis=1)])
 p0=[G,H,V]
 for val in ([s,np.arccos(mark)] if mark is not None else [s]):
  p0.append(fixed(val))
  for ang in [val,val+delta,val-delta,2*np.pi-val-delta]:
   if s-1e-12<=ang<=np.pi+1e-12:
    p0.append(cut(ang))
    p0.append(np.array([[val,ang,1.],[val,ang,-1.]]))
 allq=[]
 for p in p0:
  vals=score(p)
  allq.append(p[np.argsort(vals)[:100]])
 A=np.linspace(s,np.pi,95)
 a,c=np.meshgrid(A,A)
 ok=(a>=c)&(a+c<=2*np.pi-delta+1e-10)
 for U,V in zip(np.array_split(a[ok],10),np.array_split(c[ok],10)):
  g=np.linspace(-1,1,69)
  u=np.stack([np.repeat(U,len(g)),np.repeat(V,len(g)),np.tile(g,len(U))],axis=1)
  vals=score(u)
  allq.append(u[np.argsort(vals)[:80]])
 q=np.unique(np.vstack(allq),axis=0)
 D=np.array(list(product([-1.,0.,1.],repeat=3)))
 D[:,2]*=2
 for step in [.018,.009,.0045,.0022,.0011,.00055,.00027,.00013,.000061,.00003,.000013,.000006]:
  tmp=q[:,None,:]+D[None,:,:]*step
  tmp=np.clip(tmp,[s,s,-1.],[np.pi,np.pi,1.])
  vals=score(tmp.reshape((-1,3))).reshape(tmp.shape[:2])
  q=tmp[np.arange(len(tmp)),vals.argmin(1)]
  q[:,:2].sort(axis=1)
  q=np.unique(q.round(12),axis=0)
  if len(q)>480:q=q[np.argsort(score(q))[:480]]
 p=to_pair(q)
 p[:,:2].sort(axis=1)
 return p
