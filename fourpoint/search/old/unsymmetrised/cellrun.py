"""One asymmetric cell with the reduced solver (numerical proposal).
usage: cellrun.py NAME JSON ; keys: feats [files], ranks [per k], broken ["i,j",..] , free ["i,j",..] , floors {"0,15":.50,"8,14":.55,"3,12":.60}, D, lam, iters, own {"i,j":[lo,hi]}, center (file .npy or omitted=Z)"""
import sys,pickle,json
from lean import *
BASE=HERE.parent/'base/Thomson21-bend'
env=np.array(json.loads((BASE/'flux/live.json').read_text())['envelope'],float)/1e6
perm8=[list(map(int,p)) for p in json.loads((BASE/'bend/live.json').read_text())['permutations']]
Z=np.loadtxt(BASE/'bridge/saddle.txt'); Z/=np.linalg.norm(Z,axis=1)[:,None]; gZ=(Z@Z.T)[I,J]
key=lambda s:SLOT[tuple(int(v) for v in s.split(','))]
def orbit(k): return sorted({int(SLOT[p[I[k]],p[J[k]]]) for p in perm8})
FL={"0,15":.50,"8,14":.55,"3,12":.60}
def box(spec):
    lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915); fl=spec.get('floors',FL); floor={}
    for e,v in fl.items():
        for k in orbit(key(e)): floor[k]=v
    br={key(e) for e in spec.get('broken',[])}; fr={key(e) for e in spec.get('free',[])}
    if spec.get('allfree'): fr|=set(floor)-br
    for k,v in floor.items():
        if k in br: hi[k]=min(hi[k],v)
        elif k not in fr: lo[k]=max(lo[k],v)
    for e,(a,b) in spec.get('own',{}).items(): k=key(e); lo[k]=max(lo[k],a); hi[k]=min(hi[k],b)
    return lo,hi
def union(fs,D,lo,hi):
    fs=[f.to(D,lo,hi) for f in fs]; d=D//2; V=[[np.concatenate([f.V[r][k] for f in fs],2) for k in range(d+1)] for r in range(n)]; Vg=[np.concatenate([f.Vg[r] for f in fs]) for r in range(n)]; return Feat(D,lo,hi,V,Vg,[t for f in fs for t in f.tails])
def cut(f,rk):
    """keep the first rk[k] columns free, move the rest into the first tail"""
    if rk is None: return f
    for r in range(n):
        for k in range(len(f.V[r])):
            A=f.V[r][k]; q=min(rk[k],A.shape[2])
            if q<A.shape[2] and f.tails: raise ValueError('tails were built for other ranks')
            f.V[r][k]=A[:,:,:q]
        f.Vg[r]=f.Vg[r][:rk[0]]
    return f
if __name__=='__main__':
    name=sys.argv[1]; spec=json.loads(sys.argv[2]); D=spec.get('D',8); lo,hi=box(spec); fs=[pickle.load(open(f,'rb')) for f in spec['feats']]; F=union(fs,D,lo,hi); c=gZ
    if spec.get('center'): X=np.load(spec['center']); c=(X@X.T)[I,J]
    s=Lean(lo,hi,D,F,spec.get('lam',.0002),c); b=s.run(iters=spec.get('iters',80),every=10,name=name,rel=spec.get('rel',.01)); mu,sd=s.pairstat(); np.savez(name+'.res.npz',b=b,mean=mu,sd=sd,lo=lo,hi=hi,c=c,p=s.p,q=s.q)
    k=np.argsort(-sd*(gZ>.3))[:0]; print('RESULT',name,'BOUND %.6f'%b,'pseudo d2 %.4f'%(((mu-c)**2+sd**2).sum()),'rows',s.m,{k:round(v) for k,v in s.tm.items()},flush=True)
