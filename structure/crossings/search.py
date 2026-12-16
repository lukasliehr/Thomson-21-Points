"""Numerical proposal of affine count bounds for Thomson energy. Run in counts after building minelib.so.
Based on the root kernels in N15/Certificates/Reference/reduction/structural12/generate_counts.py.
The independent checker must evaluate actual rounded bounds.
"""
import numpy as np,sys,json,time,math,itertools,os
from pathlib import Path
import dense
from numpy.polynomial.chebyshev import chebvander
from numpy.polynomial.legendre import legvander
CAND={21:167.6416224,16:92.911655303,17:106.050404829,18:120.084467448,19:135.089467557}
def basis(n):
 i,j=np.tril_indices(n)
 return i,j,np.where(i==j,1,np.sqrt(2.))
class Model:
 def __init__(self,n,a,b,K,mode='H',L=18,st=4,degree=0):
  self.dmax=int(os.environ.get("COUNT_MAX_DEGREE",6)); self.n=n; self.a=a; self.b=b; self.K=K; self.L=L; self.st=st; self.mode=mode;self.degree=degree
  self.U=CAND[n]; self.C=math.comb(n,3)
  self.neg=[10,9,9,8,7,6,5,5,4,3,2,2,1][12-K:]
  self.pos=[6,6,5,5,4,4,4,3,3,3,2,2,1][12-K:]
  self.wide=int(os.environ.get("COUNT_WIDE",0))
  if self.wide:
   self.neg=[11,10,10,9,8,7,6,5,4,4,3,2,1][12-K:]
   self.pos=[7,6,6,5,5,4,4,4,3,3,2,2,1][12-K:]
  self.nk=[i+j for i,j in zip(self.neg,self.pos)]
  self.terms=[(0,'min'),(0,'max'),(1,'min'),(1,'max'),(1,'common')] if degree else []
  self.nk+=[degree]*len(self.terms)
  self.off=[1+2*st]
  for k in self.nk:self.off.append(self.off[-1]+k*(k+1)//2)
  self.z=self.off[-1]; self.gamma=self.z+self.L
  self.lp=self.L+1
  # Each bound is a lower bound for this linear statistic
  m=np.array([1.,0.,0.,0.]); H=np.array([-2.,1.,0.,4*n-8]); v4=np.array([-10.,0.,1.,15*n])
  self.nick=mode
  self.debit={"q":.002,"mq":.001,"m2q":.002,"m3q":.003,"Hq":.001}[mode]
  mode={"q":"0:0:0","mq":"m","m2q":"m","m3q":"m","Hq":"0:-1:0"}[mode]
  self.lp+=1
  self.goal={'H':-H*.012,'m':m*.004,'v':-v4*.003,'hm':(m-1.6*H)*.004,'vh':(-v4-2*H)*.003,'vm':(-v4-.8*m)*.003, 'vmh':(-v4-.8*m-2*H)*.003}.get(mode)
  if self.goal is None:
   cm,ch,cv=map(float,mode.split(':'));self.goal=(cm*m+ch*H+cv*v4)*.004
 def box(self,j):j=min(j,3);return [(-1.,self.a)]*(3-j)+[(self.a,self.b)]*j
 def grid(self,j,k):
  arrays=[.5*(hi+lo)+.5*(hi-lo)*np.cos(np.linspace(np.pi,0,k+1)) for lo,hi in self.box(j)]
  p=np.array(np.meshgrid(*arrays)).reshape(3,-1).T
  return self.allowed(j,p)
 def allowed(self,j,p):
  u,v,w=p.T; ok=(1-u*u-v*v-w*w+2*u*v*w>=-1.e-11)&(u<=v+1.e-10)&(v<=w+1.e-10)
  return p[ok]
 def rows(self,j,p):
  A,b=self.base_rows(min(j,3),p)
  if j==4:
   x,y,z=p.T
   def g(t):return t-.72+(t-.72)**2/.5344
   charge=g(y)+g(z)-.823*(x-.44)
   b-=self.debit
  else: charge=np.zeros(len(p))
  return np.column_stack([A,-charge]),b
 def base_rows(self,j,p):
  A=np.zeros((len(p),self.gamma+1))
  A[:,0]=-1
  v=np.array([j/(self.n-2),int(j==3),j*(j-1)/2,1/self.C])
  rhs=np.full(len(p),v@self.goal)
  A[:,self.gamma]=-self.U/self.C
  A[:,self.z:self.gamma]=-self.n/self.C
  raw=p.T
  F=[]; Q=[]; rad=[]
  slots=self.box(j)
  for i,(w,(lo,hi)) in enumerate(zip(raw,slots)):
   f=(2-2*w)**(-.5)
   A[:,self.gamma]+=f/(self.n-2)
   A[:,self.z:self.gamma]-=(2/(self.n-2))*legvander(w,self.L)[:,1:]
   edge=int(i>=3-j)
   h=chebvander((2*w-lo-hi)/(hi-lo),max(self.neg[0],self.pos[0],self.st,self.degree))
   F.append(h)
   u=raw[(i+1)%3];v=raw[(i+2)%3]
   if self.st:
    c=(1+w)*f/(self.n-2)+(v-w*u)*(2-2*u)**(-1.5)+(u-w*v)*(2-2*v)**(-1.5)
    o=1+edge*self.st
    A[:,o:o+self.st]+=h[:,:self.st]*c[:,None]
   rad.append(1-w*w)
   r=v-w*u; s=(1-w*w)*(1-u*u)
   q=[np.ones(len(w)),r]
   while len(q)<=self.K:q.append(2*r*q[-1]-s*q[-2])
   Q.append(q)
   for t,(e,name) in enumerate(self.terms):
    if e!=edge:continue
    a=j-e; wt={'min':a+2*(e-4)/(self.n-2),'max':2*(self.dmax-e)/(self.n-2)-a,'common':2/(self.n-2)-int(a==2)}[name]
    I,J,V=basis(self.degree);o=self.off[self.K+1+t]
    A[:,o:o+len(I)]-=h[:,I]*h[:,J]*(V*wt)
  for k,(g,h) in enumerate(zip(self.neg,self.pos)):
   o=self.off[k]; I,J,V=basis(g+h)
   B=np.zeros((3,g+h,len(raw[0])))
   for i in range(3):
    if i>=3-j:B[i,g:]=F[i][:,:h].T
    else:B[i,:g]=F[i][:,:g].T
   M=0.
   for i in range(3):
    r=(i+1)%3
    M+=2/(self.n-2)*rad[i]**k*B[i,I]*B[i,J]+Q[i][k]*(B[i,I]*B[r,J]+B[r,I]*B[i,J])
   A[:,o:o+len(I)]=-M.T*V
  return A,rhs
 def matrices(self,x):
  out=[]
  for k,n in enumerate(self.nk):
   I,J,V=basis(n);a=np.zeros((n,n));a[I,J]=a[J,I]=x[self.off[k]:self.off[k+1]]/V
   out.append(a)
  return out
 def mine(self,x,j):
  if os.path.exists('minelib.so'):
   from mine import search
   return search(self,j,x)
  r=self.grid(j,30);A,b=self.rows(j,r);s=b+A@x
  idx=np.argsort(s)[:75];return r[idx],s[idx]
def run(m,name,rounds):
 base=[m.grid(j,8) for j in range(5)]
 p=[m.grid(j,m.K+3) for j in range(5)]
 t0=time.time()
 for it in range(rounds):
  rr=[m.rows(j,r) for j,r in enumerate(p)]+[(-.01*np.eye(1,m.gamma+2,k=m.gamma),np.array([.02]))]
  A=np.vstack([q[0] for q in rr]); b=np.hstack([q[1] for q in rr])
  tol=[5.e-7,1.e-7,2.e-8,5.e-9,1.e-9][min(it,4)]
  x,z,nst,gap,err,bd=dense.solve(A,b,m.nk,m.lp,tol=tol,verbose=False)
  print(f'it {it} ({time.time()-t0:.2f}s) {A.shape} {nst} err {err:.1e} bound {x[0]*m.C:.7f} dual {bd*m.C:.7f} gamma {x[m.gamma]:.6g}',end=' ',flush=True)
  off=0;worst=0
  for j in range(5):
   i=len(p[j]); add,s=m.mine(x,j)
   worst=min(worst,s.min())
   if it==2:
    keep=z[off:off+i]>=np.partition(z[off:off+i],max(0,i-385))[max(0,i-385)]
    p[j]=np.vstack([base[j],p[j][keep]])
   p[j]=np.unique(np.round(np.vstack((p[j],add[s<min(0.,max(-1.e-7,.01*s.min()))])),11),axis=0)
   off+=i
  print(f'est {m.C*(x[0]+worst):.9f} loss {-worst*m.C:.2e} goal {m.goal.tolist()}',flush=True)
  np.savez(name+'.npz',x=x,dmax=m.dmax,wide=m.wide,args=np.array([m.n,m.a,m.b,m.K,m.L,m.st,m.degree]),mode=m.nick)
  if worst>-1.e-8 or err>1.e7:break
if __name__=='__main__':
 n,a,b,K,mode,degree,rounds,name=sys.argv[1:9]
 m=Model(int(n),float(a),float(b),int(K),mode,degree=int(degree))
 run(m,name,int(rounds))
