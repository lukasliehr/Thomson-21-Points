"""spoke statistics of a pseudo-solution saved as NAMEx.npy (exploration)"""
import sys; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent.parent/'sdp/entry/search')]
from cell import *
import scipy.linalg as la
name=sys.argv[1]; cfg=json.loads(Path(name+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); F=f.full; x=np.load(name+'x.npy')[f.rev]; D=m.D; c=g(Z)
lo=np.array([float(m.bounds[e][0]) for e in pairs]); hi=np.array([float(m.bounds[e][1]) for e in pairs])
def nodes(k,d=4):
    e=pairs[k]; mom=np.r_[1,x[F.eid[e]:F.eid[e]+2*d]]; T=lambda a:mom[abs(a)]
    H=np.array([[.5*(T(a+b)+T(a-b)) for b in range(d)] for a in range(d)]); X=np.array([[.25*(T(a+b+1)+T(a+b-1)+T(a-b+1)+T(a-b-1)) for b in range(d)] for a in range(d)]); w,V=la.eigh(X,H+1e-11*np.eye(d)); W=(H[0]@V)**2; return (lo[k]+hi[k])/2+(hi[k]-lo[k])/2*w,W/W.sum()
idx={t:ids for kind,t,ids in F.local if kind=='gram'}; mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
tot=0; low=0
for e,mult in (((8,14),8),((3,12),8),((0,15),4),((6,15),4),((6,7),4),((0,2),2),((8,17),4),((3,11),4),((6,17),4),((6,8),8),((0,1),4),((0,4),8)):
    k=slot[e]; t,w=nodes(k); m1=x[F.eid[e]]; m2=x[F.eid[e]+1]; mu=(lo[k]+hi[k])/2+(hi[k]-lo[k])/2*m1; sd=(hi[k]-lo[k])/2*np.sqrt(max((1+m2)/2-m1*m1,0)); pl=w[t<.52].sum()
    if c[k]>.6 and c[k]<.69: low+=mult*pl
    print(e,'x%d'%mult,'Z %.3f mean %.3f sd %.3f'%(c[k],mu,sd),'nodes',' '.join('%.3f(%.2f)'%(a,b) for a,b in zip(t,w)),'P(<.52)=%.2f'%pl)
print('expected number of broken spokes %.2f'%low)
s=(hi-lo)/2; m1=np.array([x[F.eid[e]] for e in pairs]); m2=np.array([x[F.eid[e]+1] for e in pairs]); mu=(lo+hi)/2+s*m1; v=s*s*np.maximum((1+m2)/2-m1**2,0); C=c>.55
print('delta2 %.3f: contacts %.3f, wide pairs %.3f, others %.3f'%(((mu-c)**2+v).sum(),((mu-c)**2+v)[C].sum(),((mu-c)**2+v)[(c>.3)&~C].sum(),((mu-c)**2+v)[c<=.3].sum()))
