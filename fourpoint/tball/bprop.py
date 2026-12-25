"""floating proposals for a ball about the second stationary point T, adapted from extend21/propose.py and gate/search/matrices.py : tprop.py gamma eta R count"""
import sys,os,json,lzma,time
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent; gate=here/'gate'; src=(here/'extend21/propose.py').read_text(); early=src[:src.index("print('compute fourth order'")]
CEN=sys.argv[5] if len(sys.argv)>5 else 'second'; early=early.replace("base.setup('saddle')","base.setup('%s')"%CEN)
# the soft basis needs no symmetry adaptation here
a=early.index("g=[0,5,2,9"); b=early.index("base.arrays()\nfrom base import *"); early=early[:a]+early[b:]
gam,eta,R,cnt=float(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); early=early.replace('(γ-R*R*η)','(%g-R*R*η)'%(gam+1))
sys.argv=['x','second']; ctx={'__file__':str(here/'extend21/propose.py'),'__name__':'prop'}; t0=time.time(); exec(compile(early,'propose','exec'),ctx)
base=sys.modules['base']; e=np.linalg.eigvalsh(base.V.T@base.H@base.V) if hasattr(base,'V') else None
print(CEN,'E-U %.9f'%(base.b.sum()-167.6416224),'half eigenvalues',np.round(ctx['e'][:8],4) if 'e' in ctx else np.round(e[:8],4),flush=True)
par=ctx['correct'](4); ps=ctx['ps']; ps.polys(*par); print('floor polynomials %.0fs'%(time.time()-t0),flush=True)
r=ctx['optimize']([[-.22,1.5],[1.5,.45]],gam,eta,par,(ps.A2,ps.A3),R=R,count=cnt); print('time %.0f'%(time.time()-t0))
if r: np.save(here/'W_T.npy',r[1]); import pickle; pickle.dump(dict(par=par,Ed=ps.Ed if hasattr(ps,'Ed') else None),open(here/'par_T.pkl','wb'))
if r:
    integer=lambda a:np.rint(np.asarray(a)*1e13).astype('int64').tolist(); packp=lambda P:[[list(g),integer(v)] for g,v in P.items()]; Y,M,ee=base.Y,base.M,base.e
    with lzma.open(here/('anchor_%s.xz'%CEN),'wt') as f: json.dump(dict(basis=integer(np.vstack((ee,np.hstack((Y,M[:,:36]))))),p=packp({m:v for m,v in par[0].items() if sum(m)>1}),alpha=packp(par[1]),rr=packp(par[2])),f)
    with lzma.open(here/('transverse_%s.xz'%CEN),'wt',preset=4) as f: np.savetxt(f,np.rint(r[1][9*57:]*1.e8),fmt='%d')
