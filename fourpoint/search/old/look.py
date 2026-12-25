"""statistics of a saved pseudo-solution: spoke distributions, conditional means, slack of real configurations by block type (exploration)"""
from cell import *
from clus import load
from angles import cyc
name=sys.argv[1]; cfg,m,f,F,zz,z=load(name); D=m.D; r=np.load(name+'.res.npz'); lo,hi=r['lo'],r['hi']; mu,sd,c=r['mean'],r['sd'],r['c']; x=np.load(name+'x.npy')[f.rev]
orb={}
for k in range(210): orb.setdefault(tuple(orbit(k,perm8)),k)
print('orbit rep  Z  box  mean sd  (contacts and wide pairs)')
for o,k in sorted(orb.items(),key=lambda a:-c[a[1]])[:16]: print((int(I[k]),int(J[k])),'x%d'%len(o),'Z %.3f box [%.2f,%.2f] mean %.3f sd %.3f'%(c[k],lo[k],hi[k],mu[k],sd[k]))
# distribution of a pair by maximum-entropy-free quadrature: Gauss nodes from moments (degree D -> D/2 nodes)
def nodes(k):
    e=pairs[k]; mom=np.r_[1,x[F.eid[e]:F.eid[e]+D]]; d=D//2
    # Hankel in Chebyshev basis
    T=lambda a:mom[abs(a)]; H=np.array([[.5*(T(a+b)+T(a-b)) for b in range(d+1)] for a in range(d+1)])[:d,:d]
    X=np.zeros((d,d))
    for a in range(d):
        for b in range(d): X[a,b]=.25*(T(a+b+1)+T(a+b-1)+T(a-b+1)+T(a-b-1))
    w,V=la.eigh(X,H+1e-12*np.eye(d)) if 'la' in globals() else __import__('scipy.linalg',fromlist=['eigh']).eigh(X,H+1e-12*np.eye(d)); p=(mom[:1]*0+1)*0; W=(H[0]@V)**2; return (lo[k]+hi[k])/2+(hi[k]-lo[k])/2*w,W/W.sum()
for e in ((8,14),(3,12),(0,15),(6,15),(6,7),(0,2),(3,11),(6,17)):
    t,w=nodes(slot[e]); print(e,'Gauss nodes',' '.join('%.3f(%.2f)'%(a,b) for a,b in zip(t,w)))
# correlations between spokes sharing the hex vertex 14, first moments
idx={t:ids for kind,t,ids in F.local if kind=='gram'}; mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
def corr(i,j,k):
    t=tuple(sorted((i,j,k))); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]; a,b=prs.index(tuple(sorted((i,j)))),prs.index(tuple(sorted((i,k)))); ex=[0,0,0]; ex[a]=1; ex[b]=1; v=x[idx[t][pos[tuple(ex)]]]; e1,e2=pairs[slot[prs[a]]],pairs[slot[prs[b]]]; m1,m2=x[F.eid[e1]],x[F.eid[e2]]; s1=np.sqrt((1+x[F.eid[e1]+1])/2-m1**2); s2=np.sqrt((1+x[F.eid[e2]+1])/2-m2**2); return (v-m1*m2)/(s1*s2)
for v in (12,14,6,8,0,3,17):
    N=cyc[v]; print('vertex',v,'neighbours',N,'corr'); print(np.array2string(np.array([[1. if a==b else corr(v,a,b) for b in N] for a in N]),precision=2,suppress_small=True))
# slack of real configurations by block type
def slackof(X):
    t=(X@X.T)[I,J]; xx=np.zeros(F.n); from forms import coord
    import itertools
    for k,e in enumerate(pairs):
        u=(2*t[k]-lo[k]-hi[k])/(hi[k]-lo[k]); T=np.polynomial.chebyshev.chebvander(u,D); i=F.eid[e]; sb=m.eq_by[f"M_{e[0]}_{e[1]}"]["sbox"]; Qc=coord(*sb,*m.bounds[e],D); s=np.sqrt(2-2*t[k]); xi=(2*s-sb[0]-sb[1])/(sb[1]-sb[0]); v=np.polynomial.chebyshev.chebvander(xi,2*D+1).ravel()/s; q=np.linalg.lstsq(Qc[:,1:],v-Qc[:,0],rcond=None)[0]; xx[i:i+2*D+1]=q
    for tr,ids in idx.items():
        prs=[(tr[0],tr[1]),(tr[0],tr[2]),(tr[1],tr[2])]; V=[np.polynomial.chebyshev.chebvander((2*t[slot[e]]-lo[slot[e]]-hi[slot[e]])/(hi[slot[e]]-lo[slot[e]]),D).ravel() for e in prs]
        xx[ids]=[V[0][a]*V[1][b]*V[2][c_] for a,b,c_ in mixed]
    s=F.A@xx+F.b; out=defaultdict(float)
    for b in m.psd:
        sl=slice(b['off'],b['off']+b['n']*(b['n']+1)//2); key=b['kind']+('%d'%b['k'] if b['kind']=='root' else ''); out[key]+=float(zz[sl]@s[sl])
        if b['kind']=='root': out['r%d'%b['root']]+=float(zz[sl]@s[sl])
    return out
Zc=Z; 
for nm,X in [('Z',Z),('T0',cp['T'][0])]:
    o=slackof(X); print(nm,'E-E0 %.6f'%(((2-2*(X@X.T)[I,J])**-.5).sum()-E0),{k:round(v,5) for k,v in o.items()})
