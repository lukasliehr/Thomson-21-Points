"""Symmetric labelled three-point SDP with point clusters in a nodal basis (numerical proposals only).
usage: qnt.py NAME JSON ; keys as in cell.py plus h, quads (rhombi, allstars), scan [[file,count],..], extra [[..],..], clusters [[verts,h],..], angles {tol}, sdfrom"""
import sys,os
from pathlib import Path
HERE=Path(__file__).resolve().parent; ROOT0=HERE.parent
sys.path[:0]=[str(ROOT0/'sdp/entry/search'),str(ROOT0/'lean')]
from quad import *
import deep,core,ctypes as ct,multiprocessing as mp
from clusters import Cluster
cl=ct.CDLL(str(HERE/'clus5.so')); cl.c5_alpha.restype=ct.c_double; lc=ct.CDLL(str(ROOT0/'lean/loc.so')); lc.loc_alpha.restype=ct.c_double
NTH=int(os.environ.get('NTHREAD','8')); lc.set_threads(NTH)
P=lambda a:a.ctypes.data_as(ct.c_void_p)
def ptrs(L): return (ct.c_void_p*len(L))(*[a.ctypes.data for a in L])
def _mk(a):
    vs,h,b,o,cache=a; return Cluster(vs,h,lambda e:b[e],Z[list(vs)],o,cache=cache)
def build(m,specs,cache=HERE/'cache'):
    cache.mkdir(exist_ok=True); jobs=[]
    for vs,h,o in specs: jobs.append((vs,h,{e:tuple(map(float,m.bounds[e])) for e in combinations(vs,2)},[tuple(vs.index(v) for v in q) for q in o],str(cache)))
    with mp.get_context('fork').Pool(min(NTH,len(jobs))) as p: p.map(_mk,jobs,chunksize=1)
    return [_mk(j) for j in jobs]
class Group:
    """all clusters of a run, with individual sizes; flat state arrays"""
    def __init__(g,f,m,cs):
        g.cs=cs; g.nC=len(cs); I32=lambda a:np.ascontiguousarray(a,dtype=np.int32); I64=lambda a:np.ascontiguousarray(a,dtype=np.int64); off=lambda a:I64(np.r_[0,np.cumsum(a)][:-1])
        g.N=I32([c.N for c in cs]); g.m=I32([c.V.shape[0] for c in cs]); g.nB=I32([len(c.Phi) for c in cs]); g.b0=I32(np.r_[0,np.cumsum(g.nB)][:-1]); g.nb=I32(np.concatenate([c.dims() for c in cs])); bs=[sum(int(v)**2 for v in c.dims()) for c in cs]
        g.so,g.no,g.mo,g.vo=off(bs),off(g.N),off(g.m),off([sum(c.dims()) for c in cs]); g.tS,g.tN,g.tM,g.tV=int(sum(bs)),int(g.N.sum()),int(g.m.sum()),int(g.nb.sum()); g.nu=g.tV; g.bs=bs
        arr=lambda L:[np.ascontiguousarray(a,dtype=float) for a in L]
        g.Phi=arr([np.concatenate([p.ravel() for p in c.Phi]) for c in cs]); g.w=arr([np.array(c.w) for c in cs]); g.V=arr([c.V.T for c in cs]); g.Ec=arr([c.Ec.T for c in cs]); g.Cc=arr([c.Cc.T for c in cs]); g.VVi=arr([np.linalg.inv(c.V@c.V.T) for c in cs])
        g.L=[np.zeros((c.N-c.V.shape[0],)*2) for c in cs]; g.T=[np.zeros((c.V.shape[0],c.N-c.V.shape[0])) for c in cs]; g.G=[np.zeros((c.V.shape[0],)*2) for c in cs]
        for q in ('Phi','w','V','Ec','Cc','VVi','L','T','G'): setattr(g,'p'+q,ptrs(getattr(g,q)))
        cl.c5_dims(g.nC,P(g.N),P(g.m),P(g.nB),P(g.b0),P(g.nb),P(g.so),P(g.no),P(g.mo),P(g.vo))
        idx=f.quadidx; pos=f.quadpos; g.var=[]
        for c in cs:
            v_=[]
            for ex,(a,b,d),e in c.shared:
                nz=[u for u in range(3) if e[u]]; t=(c.v[a],c.v[b],c.v[d]); pr=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]
                v_.append(f.rev[f.full.eid[pr[nz[0]]]+e[nz[0]]-1] if len(nz)==1 else f.rev[idx[t][pos[e]]])
            g.var.append(np.array(v_,int))
        g.vars=np.concatenate(g.var); g.scv=np.concatenate([c.scv[1:] for c in cs]); g.mask=np.ones(g.tM,bool); g.mask[g.mo]=False; g.cond=(max(np.abs(a).max() for a in g.Ec),max(np.abs(a).max() for a in g.Cc))
    def setcore(g,coreid): g.cid=[np.ascontiguousarray(coreid[v],dtype=np.int32) for v in g.var]; assert all((c>=0).all() for c in g.cid); g.sc_=[np.ascontiguousarray(c.scv[1:],dtype=float) for c in g.cs]; g.pcid,g.psc=ptrs(g.cid),ptrs(g.sc_)
    def eye(g,s): return np.concatenate([np.concatenate([np.eye(k).ravel()*s for k in c.dims()]) for c in g.cs])
    def fwd(g,x): S=np.empty(g.tS); cl.c5_forward(g.pPhi,g.pw,P(x),P(S)); return S
    def adj(g,Zm): r=np.empty(g.tN); cl.c5_adjoint(g.pPhi,g.pw,P(Zm),P(r)); return r
    def scale(g):
        C,Y,D=(np.empty(g.tS) for _ in range(3)); v=np.empty(g.tV); mv_=ct.c_double(); bad=cl.c5_scale(P(g.S),P(g.Z),P(C),P(Y),P(D),P(v),ct.byref(mv_))
        if bad: raise ValueError('cluster scale %d %g'%(bad,mv_.value))
        g.sc=(C,Y,D,v)
    def factor(g,reg):
        bad=cl.c5_factor(g.pPhi,g.pw,g.pEc,g.pCc,P(g.sc[2]),ct.c_double(reg),g.pL,g.pT,g.pG)
        if bad: raise ValueError('cluster factor %d'%bad)
    def scatter(g,H): cl.c5_scatter(g.pcid,g.psc,g.pG,ct.c_long(H.shape[0]),P(H))
    def nr(g,X): o=np.empty_like(X); cl.c5_nr(P(g.sc[2]),P(X),P(o)); return o
    def alpha(g,dX,prim): C,Y,D,v=g.sc; return cl.c5_alpha(P(C),P(Y),P(v),P(dX),int(prim))
    def correct(g,mu,ds,dz): C,Y,D,v=g.sc; o=np.empty_like(ds); cl.c5_correct(P(C),P(Y),P(v),P(ds),P(dz),ct.c_double(mu),P(o)); return o
    def full(g,y,c0): r=np.full(g.tM,float(c0)); r[g.mask]=y; return r
    def elim(g,r): u=np.empty(g.tN); e=np.empty(g.tM); cl.c5_elim(g.pEc,g.pCc,g.pL,g.pT,P(r),P(u),P(e)); return u,e
    def back(g,u,dy): x=np.empty(g.tN); d=g.full(dy,0.); cl.c5_back(g.pEc,g.pCc,g.pL,g.pT,P(u),P(d),P(x)); return x
    def canon(g,a): a=a.copy(); nu=np.empty(g.tM); cl.c5_canon(g.pV,g.pVVi,P(a),P(nu)); return a,nu
    def fix(g,x,y): cl.c5_fix(g.pV,g.pVVi,P(g.full(y,1.)),P(x))
    def add(g,n,nu): return np.bincount(g.vars,weights=nu[g.mask]*g.scv,minlength=n)
class QNT(NT):
    def __init__(z,f,groups,init=.25,reg=1e-13):
        z.g=g=groups; z.groups=[g]; NT.__init__(z,f,init); z.nu=z.nu+g.nu; z.reg=reg; g.setcore(f.coreid); g.S,g.Z=g.eye(1.),g.eye(init); g.x=np.zeros(g.tN); g.fix(g.x,np.zeros(len(g.vars)))
    def kkt0(z,r,a):
        g=z.g; u,e=g.elim(a); dx=NT.solve(z,r+g.add(z.n,e)); return dx,g.back(u,g.scv*dx[g.vars])
    def canon(z,res): a,nu=z.g.canon(res[1]); return res[0]+z.g.add(z.n,nu),a
    def kkt(z,r,a,itmax=6,rounds=2,tol=1e-9):
        """conjugate gradients on the subspace {V dx_c = (0,dy)}, preconditioned by the direct elimination, restarted on the true residual"""
        A=z.f.A; g=z.g; dt=lambda p,q:p[0]@q[0]+p[1]@q[1]; ax=lambda p,t,q:(p[0]+t*q[0],p[1]+t*q[1]); H=lambda u:z.canon((A.T@z.nr(A@u[0]),g.adj(g.nr(g.fwd(u[1]))))); nm=lambda p:np.sqrt(dt(p,p))
        rhs=z.canon((r,a)); u=(np.zeros_like(r),np.zeros_like(a)); e=rhs; ne=n0=nm(rhs); z.cg=0
        for rd in range(rounds):
            if ne<=tol*max(1.,n0): break
            res=e; d=z.kkt0(*res); rz=dt(res,d); p=d; v=(np.zeros_like(r),np.zeros_like(a)); bv,bn=None,ne; slow=0; hist=[]
            for k in range(itmax):
                Hp=H(p); pp=dt(p,Hp)
                if not pp>0 or not rz>0: break
                t=rz/pp; v=ax(v,t,p); res=ax(res,-t,Hp); z.cg+=1; nr_=nm(res); hist.append(nr_/max(1.,n0)); slow=slow+1 if nr_>.4*bn else 0
                if nr_<bn: bv,bn=v,nr_
                if slow>=2 or nr_<=tol*max(1.,n0): break
                d=z.kkt0(*res); rn=dt(res,d); p=ax(d,rn/rz,p); rz=rn
            if bv is None: break
            u2=ax(u,1.,bv); e2=ax(rhs,-1.,H(u2)); n2=nm(e2)
            if n2>=ne: break
            u,e,ne=u2,e2,n2
            if CGLOG: print('   cg',' '.join('%.0e'%q for q in hist),'true %.0e'%(ne/max(1.,n0)))
        z.lsr=ne/max(1.,n0); return u
    def iter(z,step=.98):
        f=z.f; A=f.A; g=z.g; mu=(z.s@z.z+g.S@g.Z)/z.nu; t=time.time(); z.scale(); g.scale(); z.tm['scale']+=time.time()-t
        t=time.time(); H=z.hess(); z.tm['asm']+=time.time()-t; t=time.time(); g.factor(z.reg); g.scatter(H); z.tm['clus']+=time.time()-t; t=time.time(); z.factor(H); z.tm['factor']+=time.time()-t; t=time.time()
        rp=A@z.x+f.b-z.s; rc=g.fwd(g.x)-g.S; R=np.zeros_like(z.z); Rc=np.zeros_like(g.S); n0=z.nr(rp); nc=g.nr(rc)
        for j in range(2):
            dx,dxc=z.kkt(A.T@(R-n0)-f.c,g.adj(Rc-nc)); ds=A@dx+rp; dz=R-z.z-z.nr(ds); dsc=g.fwd(dxc)+rc; dzc=Rc-g.Z-g.nr(dsc)
            ap=-1/min(-1/z.alpha(ds,True),g.alpha(dsc,True),-1e-12); ad=-1/min(-1/z.alpha(dz,False),g.alpha(dzc,False),-1e-12)
            if j==0:
                a1,a2=min(ap,1/step),min(ad,1/step); mu2=((z.s+a1*ds)@(z.z+a2*dz)+(g.S+a1*dsc)@(g.Z+a2*dzc))/z.nu; sig=min(.9,max(.001,(mu2/mu)**3)); sig=max(sig,.3) if min(getattr(z,'last',(1,1)))<.2 else sig; R=z.correct(sig*mu,ds,dz); Rc=g.correct(sig*mu,dsc,dzc)
        ap,ad=min(1.,step*ap),min(1.,step*ad); z.s+=ap*ds; z.x+=ap*dx; z.z+=ad*dz; g.S+=ap*dsc; g.Z+=ad*dzc; g.x+=ap*dxc; g.fix(g.x,g.scv*z.x[g.vars]); z.last=(ap,ad); z.tm['step']+=time.time()-t; return ap,ad,sig
    def cost(z):
        f=z.f; g=z.g; r=f.A.T@z.z-f.c; a,nu=g.canon(g.adj(g.Z)); r1=np.sqrt(np.sum((f.A@z.x+f.b-z.s)**2)+np.sum((g.fwd(g.x)-g.S)**2)); r=r+g.add(z.n,nu); z.nu_=nu
        return f.f0+z.x@f.c,f.f0-z.z@f.b-nu[g.mo].sum(),(z.s@z.z+g.S@g.Z)/z.nu,r1,np.sqrt(r@r+a@a)
FLOOR=1e-2; CGLOG=int(os.environ.get('CGLOG','0'))
def specs_of(s,m):
    R=rhombi(); L=[]; h=s.get('h',3)
    def add(v,h):
        v=tuple(v)
        if (v,h) not in L and not any(q==v and k>=h for q,k in L): L.append((v,h))
    for v,k in s.get('clusters',[]): add(v,k)
    for q in s.get('quads',[]):
        for v in (list(R) if q=='rhombi' else starquads(9) if q=='allstars' else []): add(v,h)
    r8=lambda vs:min(tuple(sorted(p[v] for v in vs)) for p in perm8)
    for k,h2 in s.get('starsub',[]):      # vertex plus k-1 of its cyclic neighbours
        for v in sorted({r8((v,)+c) for v in range(21) for c in combinations(cyc[v],k-1)}): add(v,h2)
    for fn,cnt in s.get('scan',[]):
        for q in json.load(open(fn))[:cnt]: add(q[1],h)
    for v in s.get('extra',[]): add(v,h)
    return [(v,k,[R[v]] if v in R and not s.get('noorient') else []) for v,k in L]
def prepare(f,m,specs):
    f.quadidx={t:ids for kind,t,ids in f.full.local if kind=='gram'}; f.quadpos={e:i for i,e in enumerate([e for e in m.exps if sum(v>0 for v in e)>1])}; cs=build(m,specs); cs.sort(key=lambda c:-c.N); gr=Group(f,m,cs); f.core=np.unique(np.concatenate([f.core,gr.vars])); f.coreid=np.full(f.n,-1,dtype=int); f.coreid[f.core]=np.arange(len(f.core)); return gr
def save(name,z,g): np.savez(name+'.sol.npz',z=z.z,x=z.x,s=z.s,Zc=g.Z,xc=g.x,verts=np.array([','.join(map(str,c.v)) for c in g.cs]),h=np.array([c.h for c in g.cs]))
def solve(name,s,cfg,G,c,keep=True):
    t0=time.monotonic(); _,m=make('case',s['D'],cfg); f=Reduced(m,G); lo=np.array([m.bounds[e][0] for e in pairs]); hi=np.array([m.bounds[e][1] for e in pairs]); nc=len(f.core)
    if s.get('angles'):
        from anglerows import addangles
        r=np.load(s['sdfrom']+'.res.npz'); print('angles',[(a,b,'%.1e'%x_,'%.1e'%y_) for a,b,x_,y_ in addangles(f,m,G,s['angles'],r['mean'],r['sd'])])
    sp_=specs_of(s,m); gr=prepare(f,m,sp_); z=QNT(f,gr); print(name,'clusters',len(sp_),'nodes',sorted({int(v) for v in gr.N}),'shared',sorted({int(v) for v in gr.m}),'conditioning %.0f %.0f'%gr.cond,'core',nc,'->',z.ng,'build %.0f'%(time.monotonic()-t0),flush=True); best=-1e30
    for i in range(s.get('iters',70)):
        if Path(name+'.stop').exists(): break
        try: a=z.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=z.cost()
        if i%6==5 or i>38: print('%d %.0f pp %.6f dd %.6f gap %.1e res %.1e %.1e step %.2f %.2f cg %d %.0e'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2,a[0],a[1],z.cg,z.lsr),flush=True)
        if r1<1e-2 and i>20 and i%3==0: np.save(name+'x.npy',z.x)
        if r2<1e-4 and dd>best:
            best=dd
            if keep: save(name,z,gr); np.save(name+'.npy',z.z); np.save(name+'x.npy',z.x)
        if s.get('primal',1) and r1<1e-3 and pp-E0<-1e-5 and gap*z.nu<s.get('rel',.01)*abs(pp-E0): print('primal value settled'); break
        if r2<5e-6 and r1<3e-3 and (pp-dd<1e-6 or (pp-E0<-.0003 and pp-dd<s.get('rel',.01)*abs(pp-E0))): break
    np.save(name+'x.npy',z.x); mass=[(float(np.trace(gr.Z[o:o+n0*n0].reshape(n0,n0))),c.v,c.h) for o,c in zip(gr.so,gr.cs) for n0 in [c.dims()[0]]]; mass.sort(reverse=True); print('cluster dual mass',[('%s'%(v,),'%.1e'%a) for a,v,h in mass])
    save(name,z,gr); mu,sd=means(f,z,lo,hi); np.savez(name+'.res.npz',best=best-E0,mean=mu,sd=sd,c=c,lo=lo,hi=hi,lam=s['lam'])
    print('RESULT %s bound-E0 %.6f primal %.6f pseudo delta2 %.4f | time %s'%(name,best-E0,pp-E0,((mu-c)**2+sd**2).sum(),{k:round(v) for k,v in z.tm.items()}),flush=True); return m,f,z,gr,best
if __name__=='__main__':
    deep.regularize(1e-13); name=sys.argv[1]; s=json.loads(sys.argv[2]); cfg,G,c,lo,hi=setup(name,s); solve(name,s,cfg,G,c)
