"""Optional numerical generation of the four witnesses. Never used by replay.
Run with BLAS threads set to one. Write only to ./proposed.
"""
import json,lzma,os,sys
from pathlib import Path
import numpy as np
import scipy.linalg as la
outdir=Path(__file__).resolve().parent/'proposed'
outdir.mkdir(exist_ok=True)
root=outdir.parent.parent
# The previous proposal modules use paths relative to push/stationary.
os.chdir(root/'push/stationary')
sys.path.insert(0,str(root/'push/stationary/search'))
import base
base.setup('saddle')
g=[0,5,2,9,18,1,6,20,10,3,8,19,14,13,12,15,16,17,4,11,7]
v=base.X[1]-base.X[5]
O=np.eye(3)-2*np.outer(v,v)/(v@v)
D=base.Y[:,1:]
E=(np.einsum("ab,ibj->iaj",O,D.reshape(21,3,2)[g])).reshape(63,2)
base.Y[:,1:]=D@np.linalg.eigh(D.T@E)[1]
base.arrays()
from base import *
from polys import *
import polys as ps
os.chdir(outdir)
def setup4(Jj=np.array([[0,1.5],[1.5,1.]]),k=5.5):
 global eig,V,K0
 Sh=np.sqrt(b)[:,None]
 AT=np.vstack((Sh*Qm,Sh*Xm,.5*flat(M.T@F@Z)))
 W=np.linalg.cholesky(AT@AT.T)
 V=la.solve_triangular(W,AT,lower=True)
 O=(W.T@la.block_diag(np.kron(Jj,np.eye(p)),Kr)@W)
 eig,N=np.linalg.eigh(O);V=N.T@V
 K0=L0.reshape(-1,s)*.5
def projected(K):
 t=K.reshape(-1,s,s).copy()
 v=np.sqrt(lam)
 d=sym(t)/v[:,None,None]
 d=(d+d.transpose(1,2,0)+d.transpose(2,0,1))
 w=1/lam
 d=d/(w[:,None,None]+w[None,:,None]+w[None,None,:])
 t-=d/v[:,None,None]
 return t.reshape(-1,s)
def correct(order,par=None,k=5.5):
 if par is None:par=(ps.vector(Y),{}, {})
 if order==1:return par
 for deg in range(2,order+1):
  pp,alpha,rr=par
  ps.polys(*par)
  q=ps.eat(B,pp,pp)
  fac=1.
  tmp=ps.u
  for j in range(2,deg+1):
   fac*=(2*j-1)/j
   tmp=ps.prod(tmp,ps.u)
   tmp={i:v for i,v in tmp.items() if sum(i)<=deg}
   q=ps.add(q,ps.sc(fac,tmp))
  for g in inds(deg):
   x=ps.G[g]
   d=ps.Dp[g]
   pp[g]=-.5*Z[:,:36]@x[:36]-.5*U.T@d
   rr[g]=k**.5*x[36:]-k*d
   alpha[g]=q[g]
 return par
def fromuv(P,u,v):
 rows=[]
 for i in inds(u):
  row=[]
  for j in inds(v):
   w=tuple(a+b for a,b in zip(i,j))
   row.append(P[w]*weight(i)*weight(j)/weight(w)**2)
  rows.append(row)
 return np.block(rows)
def make(par,γ,S):
 H0,C=S
 pp={j:v for j,v in par[0].items() if sum(j)==2}
 cross=ma(pp,lambda v:np.kron((M.T@v)[None,:],np.eye(s)))
 C=add(C,sc(2*γ,cross))
 H0=add(H0,sc(γ,prod(pp,pp,lambda a,b:np.eye(s)*(a@b))))
 k1=stack(H0,1).reshape(-1,s)
 k2=stack(H0,2).reshape(-1,s)*0
 k3=fromuv(H0,1,2)
 k4=fromuv(H0,2,2)
 k11=fromuv(H0,1,1)
 c1=stack(C,1).reshape(-1,s*s)
 c2=stack(C,2).reshape(-1,s*s)
 return k1,k2,k3,k4,k11,c1,c2
def optimize(jj,γ,η,par,S,R=.216,count=115):
 k1,k2,k3,k4,k11,c1,c2=make(par,γ,S)
 setup4(np.array(jj));e=eig
 print('min eig',e.min(),flush=True)
 if γ+e.min()<=0:return None
 K=np.vstack((k1,k2,K0*2))*.5
 def sub(v):return (v-V.T@((e/(e+γ))[:,None]*(V@v)))/γ
 cross=np.vstack((c1,c2))*.5; Block=np.block([[k11+np.eye(s*3)*(γ-R*R*η),k3*.5],[k3.T*.5,k4+np.eye(s*6)*η]])
 F=sub(cross.T)
 vals=np.linalg.eigvalsh(Block-cross@F)
 print('block',vals.min(),end=' ',flush=True)
 if vals.min()<=0: print('');return None
 T=np.linalg.inv(Block-cross@F)
 def mv(U):
  a,b=U[:s*9],U[s*9:]
  c=T@(a-F.T@b)
  d=sub(b)-F@c
  return np.vstack((c,d))
 def proj(K):
  a=K[:s*9].reshape(-1,s,s)
  out=(a-a.transpose(0,2,1))*.5
  return np.vstack((out.reshape(-1,s),projected(K[s*9:])))
 vals0=vals.min()
 acc=np.zeros_like(K)
 for it in range(count):
    mu=.13*(1-it/count)**2+.001
    Y=K+acc
    W=mv(Y)
    vals,D=np.linalg.eigh(Y.T@W)
    t=np.exp((vals-vals[-1])/mu)
    step=proj((W@D*t)@D.T)
    acc=.82*acc-min(1.6,.18*min(γ+e.min(),vals0))*step*min(1,mu*45)
    K=K+acc
 cost=np.linalg.eigvalsh(K.T@mv(K))[-1]
 print('cost',round(cost,5),'rad',round(np.sqrt(abs((1-cost)/γ)),4),'left',round(1-cost-γ*R**2,4),flush=True)
 return cost,K
def subject(xi,mu,k=5.5,report=False,a=.3):
 PP=np.kron(X@np.linalg.solve(X.T@X,X.T),np.eye(3))
 Hx=H+mu*((xi-1)*I-xi*PP)
 M0=np.hstack((Y,M))
 lam,V=np.linalg.eigh(M0.T@Hx@M0)
 if lam.min()<.01: return None
 Mc=M0@V
 Z=Mc/np.sqrt(lam)
 def Cmat(v,t1,t2):
  return ((v.T@TJ.T*b)@flat(t1.T@B@t2)*3+(v.T@BF.T)@flat(t1.T@F@t2)+(v.T@TJ.T*b)@flat(outer(TJ@t1,TJ@t2))*2.5).reshape(v.shape[1],t1.shape[1],t2.shape[1])
 C0=Cmat(Z,Z,Z)
 C0=(C0+C0.transpose(1,2,0)+C0.transpose(2,0,1))/3
 weights=1/lam
 L0=3*C0*(weights*np.sqrt(lam))[:,None,None]/(weights[:,None,None]+weights[None,:,None]+weights[None,None,:])
 K=L0.reshape(-1,60)*.5
 At=np.vstack([np.sqrt(b)[:,None]*flat(Mc.T@B@Z),np.sqrt(b)[:,None]*flat(outer(TJ@Mc,TJ@Z)),.5*flat(Mc.T@F@Z)])
 W=np.linalg.cholesky(At@At.T)
 O=W.T@la.block_diag(np.kron([[-a,1.5],[1.5,1-a]],np.eye(p)),Kr)@W
 eig,V=np.linalg.eigh(O);KB=V.T@la.solve_triangular(W,At@K,lower=True)
 best=(0,)
 for gc in np.arange(-eig[0]+.10,25,.05):
  score=np.linalg.eigvalsh((K.T@K-KB.T@((eig/(eig+gc))[:,None]*KB))/gc)[-1]
  if score<1:best=max(best,(np.sqrt((1-score)/gc),gc,score))
 if report:return (lam,Mc,K,best,eig)
 return np.round([lam.min(),-eig[0],*best],3)
def integer(arr):return np.rint(arr*1e13).astype('int64').tolist()
def pack(P):return [[list(g),integer(v)] for g,v in P.items()]
print('compute fourth order',flush=True)
par=correct(4)
ps.polys(*par)
S=(ps.A2,ps.A3)
data=dict(basis=integer(np.vstack((e,np.hstack((Y,M[:,:36]))))),p=pack({m:v for m,v in par[0].items() if sum(m)>1}),alpha=pack(par[1]),rr=pack(par[2]))
with lzma.open('anchor.xz','wt') as f:json.dump(data,f)
cost,witness=optimize([[-.3,1.5],[1.5,.25]],11.5,35,par,S)
with lzma.open('joint.xz','wt') as f:np.savetxt(f,np.rint(witness*1e7),fmt='%d')
if __name__=='__main__':
 import lzma,json
 out=[]
 for χ,R,a in [(2.4,.38,.35),(1.6,.30,.29),(1.35,.245,.23),(1.215,.224,.205)]:
  lam,Mc,K,best,eig=subject(χ,4.4,report=True,a=a)
  print(χ,R,a,np.linalg.norm(TJ@Mc,axis=1).max(),best,flush=True)
  out.append([round(χ*1000),round(R*1e3),round(a*1000),round(best[1]*1000),np.rint(np.vstack((lam,Mc))*1e10).astype("int64").tolist()])
 with lzma.open("cascade.xz","wt") as f:json.dump(out,f)
