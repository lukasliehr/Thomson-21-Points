"""Which quadruples are inconsistent in a saved pseudo-solution?  Distance of the 4-triple moments (degree <= 2h part) from the hull of real 4-point configurations (exploration).
usage: qscan.py RUN seconds_per_cluster [maxdeg]"""
from hull import *
import hull
def reps():
    out={}
    for q in combinations(range(21),4):
        r=min(tuple(sorted(p[v] for v in q)) for p in perm8); out[r]=out.get(r,0)+1
    return out
if __name__=='__main__':
    name,BUD=sys.argv[1],float(sys.argv[2]); md=int(sys.argv[3]) if len(sys.argv)>3 else 6; cfg,M_,f=prep(name); GET=tri_moments(f,np.load(name+'x.npy')); hull.M_=M_; hull.GET=GET; hull.BUD=BUD; zz=g(Z)
    if md<M_.D:   # compare only moments of degree <= md
        old=Clu.__init__
        def init(s,verts,m,get,D):
            old(s,verts,m,get,D); nt=len(s.tr); ke=np.array([sum(e)<=md for e in s.ex]); s.keep=np.concatenate([np.tile(ke,nt),np.tile(np.arange(1,D+1)<=md,len(s.ed))]); s.m0=s.m0[s.keep]
        om=Clu.mom
        def mom(s,X): a,b,c=om(s,X); return a[:,s.keep],b,c
        Clu.__init__=init; Clu.mom=mom
    R=reps(); near=lambda q:sum(zz[slot[e]]>.3 for e in combinations(q,2)); L=sorted(R,key=lambda q:-near(q)); lim=int(os.environ.get('MINNEAR','2')); L=[q for q in L if near(q)>=lim]
    with mp.get_context('fork').Pool(int(os.environ.get('NTHREAD','8'))) as P: res=P.map(job,list(enumerate(L)),chunksize=1)
    res=[(h,q,R[q],near(q)) for (q,n0,h,h2,sep,nw,it) in res]; res.sort(reverse=True); json.dump([(float(h),[int(v) for v in q],int(a),int(b)) for h,q,a,b in res],open(name+'.quads.json','w'))
    print(name,'quadruple orbits tested',len(res),'of',len(R)); print('worst',[(q,'%.2f'%h,'x%d'%a,'contacts %d'%b) for h,q,a,b in res[:40]])
    for lv in (6,5,4,3,2,1,0):
        v=[h for h,q,a,b in res if b==lv]
        if v: print('near pairs',lv,'count',len(v),'median %.3f max %.3f'%(np.median(v),max(v)))
