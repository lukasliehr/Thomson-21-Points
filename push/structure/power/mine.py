import os,ctypes
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.ndimage import minimum_filter
lib=ctypes.CDLL(str(Path(__file__).with_name('minelib.so')))
lib.many.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p]
lib.angular.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p]
lib.angular.restype=ctypes.c_double
mat=np.array([[-1.,1.,1.],[1.,-1.,1.],[1.,1.,-1.],[-1.,-1.,-1.]])
rhs=np.array([0.,0.,0.,-2*np.pi])
cons=[dict(type='ineq',fun=lambda x:mat@x-rhs,jac=lambda x:mat)]
def search(m,j,x):
 V=np.array([j/(m.n-2),int(j==3),j*(j-1)/2,1/m.C])
 z=x[m.z:m.gamma];gamma=x[m.gamma]
 c=V@m.goal+.004*x[-1]*(2*j/(m.n-2)-int(j==3)-(76-m.target)/m.C)-x[0]-m.U/m.C*gamma-m.n/m.C*z.sum()
 par=np.concatenate([[m.n,j,m.K,m.L,m.st,m.degree,m.dmax,m.a,m.b,c,gamma],z,x[1:1+2*m.st],m.neg,m.pos]+[a.ravel() for a in m.matrices(x)]+[np.array([m.pow])])
 lo,hi=np.array(m.box(j)).T
 an0,an1=np.arccos(hi),np.arccos(lo)
 k=25
 grid=np.array(np.meshgrid(*np.linspace(an0,an1,k).T,indexing='ij')).reshape(3,-1).T
 ok=(grid@mat.T>=rhs-1.e-11).all(axis=1)
 p=np.ascontiguousarray(np.cos(grid[ok])); s=np.empty(len(p))
 lib.many(len(p),p.ctypes.data,par.ctypes.data,s.ctypes.data)
 t=np.full(len(grid),np.inf);t[ok]=s
 good=(minimum_filter(t.reshape((k,k,k)),size=3).ravel()==t)&ok
 good&=(grid[:,0]>=grid[:,1]-1.e-10)&(grid[:,1]>=grid[:,2]-1.e-10)
 starts=grid[good][np.argsort(t[good])[:80]]
 # Also seed minima on the two determinant facets (triangle equality and perimeter 2 pi).
 for sign,offset in [(1.,0.),(-1.,2*np.pi)]:
  iz,iy=np.meshgrid(*np.linspace(an0[1:],an1[1:],2*k).T,indexing="ij")
  ix=offset+sign*(iz+iy); mesh=np.column_stack([v.ravel() for v in (ix,iz,iy)])
  ok=((mesh>=an0-1.e-11)&(mesh<=an1+1.e-11)).all(axis=1)
  ok&=(mesh[:,0]>=mesh[:,1]-1.e-10)&(mesh[:,1]>=mesh[:,2]-1.e-10)
  if not ok.any(): continue
  p=np.ascontiguousarray(np.cos(mesh[ok])); s=np.empty(len(p)); lib.many(len(p),p.ctypes.data,par.ctypes.data,s.ctypes.data)
  t=np.full(len(mesh),np.inf);t[ok]=s;good=(minimum_filter(t.reshape(ix.shape),size=3).ravel()==t)&ok
  starts=np.vstack([starts,mesh[good][np.argsort(t[good])[:25]]])
 # Include the antipodal line exactly.
 line=np.linspace(max(an0[2],np.pi-an1[1]),min(an1[2],np.pi-an0[1],np.pi/2),k*3)
 if an1[0]==np.pi and line[-1]>line[0]:
  mesh=np.column_stack([np.full(len(line),np.pi),np.pi-line,line]); p=np.ascontiguousarray(np.cos(mesh));s=np.empty(len(p));lib.many(len(p),p.ctypes.data,par.ctypes.data,s.ctypes.data)
  starts=np.vstack([starts,mesh[minimum_filter(s,size=3)==s]])
 bounds=list(zip(an0,an1))
 def fun(x):
  gr=np.empty(3)
  y=lib.angular(x.ctypes.data,par.ctypes.data,gr.ctypes.data)
  return y,gr
 out=[]
 for p0 in starts:
  res=minimize(fun,p0,jac=True,bounds=bounds,constraints=cons,method='SLSQP',options={'ftol':1.e-11,'maxiter':30})
  if (mat@res.x-rhs).min()>=-1.e-7:out.append(np.sort(np.cos(res.x)))
  else:out.append(np.sort(np.cos(p0)))
 pp=np.unique(np.round(out,9),axis=0)
 ss=np.empty(len(pp));lib.many(len(pp),pp.ctypes.data,par.ctypes.data,ss.ctypes.data)
 A,b=m.rows(j,pp)
 assert abs(A@x+b-ss).max()<2.e-8
 return pp,ss
