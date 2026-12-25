"""simulate one round of bound tightening: boxes mean +- kappa*sqrt(mult)*sd of a pseudo-solution for chosen orbit classes; prints a JSON box"""
import sys,json; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent.parent/'sdp/entry/search')]
from cell import *
name,kap,cls=sys.argv[1],float(sys.argv[2]),sys.argv[3]; r=np.load(name+'.res.npz'); mu,sd,c,lo,hi=(r[k] for k in ('mean','sd','c','lo','hi')); out={}; seen=set()
sp_={slot[e] for e in ((8,14),(3,12),(0,15),(6,15))}; wide={slot[e] for e in ((6,7),(0,2),(8,17))}
for k in range(210):
    o=orbit(k,perm8)
    if o[0] in seen: continue
    seen.add(o[0]); kind='spoke' if sp_&set(o) else 'wide' if wide&set(o) else 'strong' if c[k]>.55 else 'far'
    if kind[0] not in cls: continue
    w=kap*np.sqrt(len(o))*sd[o].mean(); a,b=max(lo[k],mu[k]-w),min(hi[k],mu[k]+w)
    if a>lo[k]+1e-4 or b<hi[k]-1e-4: out['%d,%d'%(I[k],J[k])]=[round(float(a),4),round(float(b),4)]
print(json.dumps(out))
