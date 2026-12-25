"""Optional numerical generation of the sparse cuts with CVXPY and Clarabel."""
import numpy as np
import json
from pathlib import Path
root=Path(__file__).resolve().parent.parent
outdir=root/'extend21/proposed'
outdir.mkdir(exist_ok=True)
def load(p):return json.loads((root/p).read_text())
front=load('advance/final/frontier.json')
chart=load('advance/final/chart.json')
layout=load('continuum/labels.json')
labels=np.array(front['reference_to_record'])
def normalized(f):
    a=np.loadtxt(root/f)
    return a/np.linalg.norm(a,axis=1)[:,None]
P=normalized('local/reference.txt')
X=normalized('bridge/saddle.txt')
I,J=np.triu_indices(21,1)
def edges(ls):
 return set.intersection(*[{tuple(sorted((p.index(i),p.index(j)))) for i,j in front['cases'][int(k)]['edges']} for k,p in ls.items()])
import cvxpy as cp
tau=np.array([1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6])
G=P@P.T
Zgram=X@X.T
W=X@np.linalg.solve(X.T@X,X.T)
R=G[tau][:,tau]
def fit(E,G):
 s=G[I,J]
 m=.5*np.power(2-2*s,-1.5)
 c=np.power(2-2*s,-.5).sum()-2*m@s-167.6416224
 S=np.zeros((21,21));S[I,J]=m;S=S+S.T
 r=tuple(np.argsort(labels)[np.asarray(E)].T)
 d=cp.Variable(21)
 w=cp.Variable(len(E))
 z=cp.Variable(nonneg=True)
 b=cp.Variable()
 B=np.zeros((21*21,len(E)));B[r[0]*21+r[1],np.arange(len(E))]=.5
 V=cp.reshape(B@w,(21,21),order='C')
 M=cp.diag(d)+S+V+V.T-z*(np.eye(21)-W)
 constr=[M >>0,b<=c-cp.sum(d)+z*.03629-w@G[r],z<=10]
 objective=b-.00008*cp.norm(w,1)
 P0=cp.Problem(cp.Maximize(objective),constr)
 P0.solve(solver='CLARABEL',tol_gap_abs=1e-8,tol_gap_rel=1e-8,tol_feas=1e-8,max_iter=100)
 return b.value,z.value,np.abs(w.value).sum(),w.value,d.value
def proposal(edgeset,scope):
 for name,center in [('P',G),('tau',R)]:
  b,z,w,c,d=fit(edgeset,center)
  c=np.rint(c*1e8).astype('int64');d=np.rint(d*1e8).astype('int64')+250
  if z<.001:continue
  z=int(np.rint(z*1e8))
  s=center[I,J]
  C=((2-2*s)**(-.5)-(2-2*s)**(-1.5)*s).sum()-d.sum()/1e8
  limit=int(np.floor((C-167.6416224)*1e8+z*.03629-1))
  ti=center[tuple(np.argsort(labels)[edgeset].T)]
  width=int(np.floor((limit-c@ti)*1e6/np.abs(c).sum()))
  if width<5:continue
  print(scope,name,len(edgeset),z,width)
  yield dict(scope=scope,center=name,edges=list(edgeset),w=c.tolist(),d=d.tolist(),z=z,limit=limit,width=width)

claims=[]
for support,origin in [(sorted(edges(dict(enumerate(chart['permutations'])))),'chart'),(sorted(edges(layout)),'layout')]:
 claims.extend(proposal(support,origin))
 while len(support)>44:
  _,_,_,w,_=fit(support,G)
  support.pop(int(np.argmin(np.abs(w))))
 claims.extend(proposal(support,origin))
for j,p in layout.items():
 claims.extend(proposal(sorted(edges({j:p})),j))
(outdir/'edges.json').write_text(json.dumps(claims,separators=(',',':')))
