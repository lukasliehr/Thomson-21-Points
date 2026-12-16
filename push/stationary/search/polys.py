from base import *
from math import factorial
from collections import defaultdict
def inds(d):return [(i,j,d-i-j) for i in range(d,-1,-1) for j in range(d-i,-1,-1)]
def weight(g):return np.sqrt(factorial(sum(g))/np.prod([factorial(v) for v in g]))
def one(v):return {(0,0,0):v}
def vector(v):return {g:t for g,t in zip(inds(1),v.T)}
def quad(v):
 w=v.reshape(-1,3,3)
 return {g:t for g,t in zip(inds(2),np.stack([w[:,0,0],w[:,0,1]+w[:,1,0],w[:,0,2]+w[:,2,0],w[:,1,1],w[:,1,2]+w[:,2,1],w[:,2,2]]))}
def add(*args):
 r=defaultdict(int)
 for v in args:
    for m,w in v.items():r[m]+=w
 return dict(r)
def ma(P,f):return {m:f(v) for m,v in P.items()}
def sc(c,P):return ma(P,lambda x:c*x)
def prod(P,Q,f=lambda a,b:a*b):
 r=defaultdict(int)
 for (a,b,c),u in P.items():
    for (x,y,z),v in Q.items():r[a+x,b+y,c+z]+=f(u,v)
 return dict(r)
def eat(E,P,Q):return prod(P,Q,lambda a,b:(a@E)@b)
def tilt(E,P,Q):return prod(P,Q,lambda a,b:((a@E).T)@b)
def stack(P,d):return np.stack([P[g]/weight(g) for g in inds(d)])
def eval(P,y):return sum(np.prod(y**np.array(m))*v for m,v in P.items())
def polys(pp=add(vector(Y),quad(Rr)),alpha=quad(a2),rr=quad(Rrad)):
 global A2,A3,t,u,Dp,Vg,Ed,G,L0,par
 par=pp,alpha,rr
 act=lambda M,P:ma(P,lambda v:M@v)
 dot=lambda P,Q:prod(P,Q,lambda a,b:a@b)
 x=act(TJ,pp)
 Dp=eat(F,pp,pp)
 t=add(x,alpha)
 u=add(x,eat(B,pp,pp))
 Vg=ma(pp,lambda w:2*(w@B)@Z)
 t2=prod(t,t);t3=prod(t2,t)
 pu=add(sc(3,t),sc(3,t2),t3)
 pt=add(sc(-3,t),sc(-1.5,t2),sc(3,u),sc(6,prod(u,t)),sc(3,prod(u,t2)))
 Ed=add(dot(pp,act(AF,pp)),dot(Dp,add(act(BF,pp),sc(.25,act(Kr,Dp)))),sc(-1,dot(rr,add(act(U,pp),sc(.5,Dp)))),ma(add(prod(u,pu),sc(-1.5,t2),sc(-.5,t3)),lambda a:a@b))
 G=add(sc(2,act( Z.T@AF,pp)),act(Z.T@BF.T,Dp),sc(2,tilt(F@Z,pp,add(act(BF,pp),sc(.5,act(Kr,Dp)),sc(-.5,rr)))),act(-Z.T@U.T,rr),act(h0.T,sc(b,add(pu,pt))),tilt(B@Z,pp,sc(2*b,pu)))
 J1=ma(pp,lambda p:(p@F)@Z)
 p1=add(one(np.full(p,3.0)),sc(6,t),sc(3,t2))
 A2=add(one(Z.T@H@Z),ma(pp,lambda v:2*sym(((v@F)@Z).T@BF@Z)),ma(add(act(BF,pp),sc(.5,act(Kr,Dp)),sc(-.5,rr)),lambda v:np.einsum('p,pij->ij',v,Dz)),prod(J1,J1,lambda a,b:a.T@Kr@b),ma(pu,lambda v:np.einsum('p,pij->ij',v*b,Qz)),prod(p1,Vg,lambda v,G:sym(G.T@((b*v)[:,None]*h0))),ma(add(sc(4.5,t),sc(3,t2),sc(3,u),sc(3,prod(t,u))),lambda v:h0.T@((v*b)[:,None]*h0)))
 # third coefficient as rank structured products with quadratic map
 C0=C(Z,Z,Z)
 weights=1/lam
 L0=3*C0*(weights*np.sqrt(lam))[:,None,None]/(weights[:,None,None]+weights[None,:,None]+weights[None,None,:])
 A3=add(ma(J1,lambda J:J.T@Kr@flat(M.T@F@Z)),ma(add(sc(6,t),sc(3,t2)),lambda v:h0.T@((b*v)[:,None]*Qm)),ma(add(sc(3,t),u),lambda v:h0.T@((b*v)[:,None]*Xm)),prod(add(one(np.full(p,3.0)),sc(3,t)),Vg,lambda v,G:G.T@((b*v)[:,None]*Xm)))
polys()
