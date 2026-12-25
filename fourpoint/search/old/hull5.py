"""hull test (see hull.py) for larger clusters of a run in this directory: hull5.py RUN seconds maxdeg kind"""
import sys; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent.parent/'sdp/entry/search')]
from qscan import *
import hull,qscan
if __name__=='__main__':
    name,BUD,md,kind=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; cfg,M_,f=prep(name); hull.M_=M_; hull.GET=tri_moments(f,np.load(name+'x.npy')); hull.BUD=BUD
    old=Clu.__init__
    def init(s,verts,m,get,D):
        old(s,verts,m,get,D); nt=len(s.tr); ke=np.array([sum(e)<=md for e in s.ex]); s.keep=np.concatenate([np.tile(ke,nt),np.tile(np.arange(1,D+1)<=md,len(s.ed))]); s.m0=s.m0[s.keep]
    om=Clu.mom
    def mom(s,X): a,b,c=om(s,X); return a[:,s.keep],b,c
    Clu.__init__=init; Clu.mom=mom
    HS={tuple(sorted(e)) for e in HE}; rep=lambda vs:min(tuple(sorted(p[v] for v in vs)) for p in perm8); out=set()
    if kind=='star': out={rep((v,)+tuple(cyc[v])) for v in range(21)}
    if kind=='five':
        for v in range(21):
            for c in combinations(cyc[v],4): out.add(rep((v,)+tuple(c)))
    if kind=='quad':
        for v in range(21):
            for c in combinations(cyc[v],3): out.add(rep((v,)+tuple(c)))
    out=sorted(out)
    with mp.get_context('fork').Pool(int(os.environ.get('NTHREAD','8'))) as P: res=P.map(job,list(enumerate(out)),chunksize=1)
    res.sort(key=lambda r:-r[2]); print(name,kind,'moments of degree <=',md,'|',' ; '.join('%s |m| %.1f dist %.3f (half %.3f)'%(r[0],r[1],r[2],r[3]) for r in res[:14]))
