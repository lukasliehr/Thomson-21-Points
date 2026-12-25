import sys,pickle
from cellrun import *
name,feat,spec=sys.argv[1],sys.argv[2],json.loads(sys.argv[3]); D=spec.get('D',8); lo,hi=box(spec); F=union([pickle.load(open(feat,'rb'))],D,lo,hi)
s=Lean(lo,hi,D,F,spec.get('lam',.0002),gZ); b=s.run(iters=80,every=10,rel=spec.get('rel',.02)); R=s.fullroot(); ZR=rootdual(s)
pickle.dump(dict(D=D,lo=lo,hi=hi,ST=s.S[0].astype('f4'),ZT=s.Z[0].astype('f4'),S1=s.S[1],Z1=s.Z[1],SR=R,ZR=ZR,p=s.p,q=s.q,ex=s.ex,b=b),open(name+'.sol','wb'),protocol=4); print('saved',name,b)
g=s.g; o=0
for b_,nn in enumerate(g.nb): sl=slice(o,o+nn*nn); a=np.linalg.norm(s.Z[0][:,sl],axis=1); c=np.linalg.norm(s.S[0][:,sl],axis=1); q=a/c; print('triple block',b_,'|Z| quantiles',np.quantile(a,[0,.1,.5,.9,1]),'|S| median',np.median(c),'ratio quantiles',np.quantile(q,[0,.1,.5,.9,1])); o+=nn*nn
o=0
for b_,nn in enumerate(g.nb1): sl=slice(o,o+nn*nn); a=np.linalg.norm(s.Z[1][:,sl],axis=1); c=np.linalg.norm(s.S[1][:,sl],axis=1); print('pair block',b_,'ratio quantiles',np.quantile(a/c,[0,.1,.5,.9,1])); o+=nn*nn
for k in range(s.nk):
    q=[]
    for r in range(n):
        nn=nk_(D,k); fs=np.r_[[1.]*(k==0),np.concatenate([np.ones(nn) if j==r else 1/np.sqrt(np.array([s.Pjj[SLOT[r,j]][k][a,a,0] for a in range(nn)])) for j in range(n)])]; q.append(np.linalg.norm(ZR[r,k]/fs[:,None]/fs)/np.linalg.norm(R[r,k]*fs[:,None]*fs))
    print('root k',k,'ratio min/med/max',min(q),np.median(q),max(q))
