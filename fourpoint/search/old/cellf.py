"""cell.py plus linear stationarity rows (numerical proposals only).
For every ordered pair (i,k) and h=0..H:  E[ sum_j f'(t_ij)(t_jk - t_ij t_ik) T_h(s_ik) ] = 0,   valid at any critical configuration.
f'(t) and t f'(t) are replaced by Chebyshev fits of degree D-1-h on the pair box; the fit error enters as a tolerance (times s['tol']).
JSON keys as in cell.py plus  force: {"H":1, "tol":1.0, "q":null (max fit degree)}
"""
from cell import *
from angles import tri_moments
CH=np.polynomial.chebyshev
def fit1(fun,lo,hi,d):
    """Chebyshev fit of degree d in the scaled variable; returns coefficients and sup error (sampled, padded)"""
    m,r=(lo+hi)/2,(hi-lo)/2; N=400; x=np.cos(np.pi*(np.arange(N)+.5)/N); y=fun(m+r*x)
    c=2/N*CH.chebvander(x,N-1)[:, :d+8].T@y; c[0]/=2; tail=c[d+1:]; c=c[:d+1].copy()
    u=np.linspace(-1,1,2001); e=fun(m+r*u)-CH.chebval(u,c); s=(e.max()+e.min())/2; c[0]+=s
    return c,(e.max()-e.min())/2*1.001+1e-12
fp=lambda t:(2-2*t)**-1.5
def addforce(f,m,G,opt,lo,hi):
    D=m.Dm*2 if not hasattr(m,'D') else m.D
    D=opt.get('D',D); H=opt.get('H',1); tolf=opt.get('tol',1.); qmax=opt.get('q') or 99
    mid,rad=(lo+hi)/2,(hi-lo)/2
    idx={t:ids for kind,t,ids in f.full.local if kind=='gram'}
    mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
    seen=set(); reps=[]
    for i in range(21):
        for k in range(21):
            if i==k or (i,k) in seen: continue
            seen|={(p[i],p[k]) for p in G}; reps.append((i,k))
    cache={}
    def fits(e,d):
        if (e,d) not in cache:
            k=slot[e]; cache[e,d]=(fit1(fp,lo[k],hi[k],d),fit1(lambda t:t*fp(t),lo[k],hi[k],d))
        return cache[e,d]
    pr=lambda a,b:(min(a,b),max(a,b))
    rows=[]; rhs=[]; tols=[]; info=[]; need=set()
    n=f.n
    for i,k in reps:
        eik=pr(i,k); sk=slot[eik]
        for h in range(H+1):
            d=min(D-1-h,qmax); row=defaultdict(float); const=0.; tol=0.
            Th=np.eye(h+1)[h]
            # j = k term: f'(t)(1-t^2) T_h(s), one variable
            c,er=fit1(lambda t:fp(t)*(1-t*t)*CH.chebval((t-mid[sk])/max(rad[sk],1e-12),Th),lo[sk],hi[sk],D)
            const+=c[0]; tol+=er
            for a in range(1,len(c)): row[f.rev[f.full.eid[eik]+a-1]]+=c[a]
            for j in range(21):
                if j in (i,k): continue
                eij,ejk=pr(i,j),pr(j,k); (c1,e1),(c2,e2)=fits(eij,d); sj=slot[ejk]
                t=tuple(sorted((i,j,k))); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]; P=[prs.index(eij),prs.index(eik),prs.index(ejk)]
                # terms: c1(s_ij) T_h(s_ik) (mid_jk + rad_jk s_jk)  -  c2(s_ij) T_h(s_ik)(mid_ik + rad_ik s_ik)
                terms=defaultdict(float)
                for a in range(d+1):
                    terms[a,h,0]+=c1[a]*mid[sj]; terms[a,h,1]+=c1[a]*rad[sj]
                    terms[a,h,0]-=c2[a]*mid[sk]
                    if h==0: terms[a,1,0]-=c2[a]*rad[sk]
                    else: terms[a,h+1,0]-=c2[a]*rad[sk]/2; terms[a,h-1,0]-=c2[a]*rad[sk]/2
                tol+=e1*max(abs(lo[sj]),abs(hi[sj]))+e2*max(abs(lo[sk]),abs(hi[sk]))
                for (a,b,c_),v in terms.items():
                    ex=[0,0,0]; ex[P[0]]=a; ex[P[1]]=b; ex[P[2]]=c_; ex=tuple(ex); nz=[u for u in range(3) if ex[u]]
                    if not nz: const+=v
                    elif len(nz)==1: row[f.rev[f.full.eid[prs[nz[0]]]+ex[nz[0]]-1]]+=v
                    else: row[f.rev[idx[t][pos[ex]]]]+=v
            rows.append(row); rhs.append(const); tols.append(tol*tolf+1e-9); info.append((i,k,h))
    # two one-sided rows each, scaled
    data=[];ri=[];ci=[];b=[]
    for q,(row,c,t) in enumerate(zip(rows,rhs,tols)):
        s=opt.get('scale',1.)
        for sg in (1,-1):
            r=2*q+(0 if sg==1 else 1)
            for v,w in row.items(): ri.append(r);ci.append(v);data.append(sg*w*s)
            b.append((t+sg*c)*s)
        need|=set(row)
    base=len(f.b)
    A=sp.csr_matrix((data,(ri,ci)),shape=(len(b),n))
    f.core=np.unique(np.r_[f.core,np.array(sorted(need))]); f.coreid=np.full(n,-1,dtype=int); f.coreid[f.core]=np.arange(len(f.core))
    f.A=sp.vstack((f.A,A),format='csr'); f.b=np.r_[f.b,b]; f.nu+=len(b)
    ids=(base+np.arange(len(b)))[:,None]; f.groups[1]=np.vstack([f.groups[1],ids]) if 1 in f.groups else ids
    f.force=(info,np.array(tols),base)
    return info,np.array(tols)
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2]) if sys.argv[2][0]=='{' else json.loads(Path(sys.argv[2]).read_text())
    cfg,G,c,lo,hi=setup(name,s); t0=time.monotonic()
    b0=np.array([[float(v) for v in cfg['bounds'][k]] for k in range(210)]) if isinstance(cfg.get('bounds'),list) else None
    _,m=make('case',s['D'],cfg); f=Reduced(m,G); nc=len(f.core)
    lo2=np.array([m.bounds[e][0] for e in pairs]); hi2=np.array([m.bounds[e][1] for e in pairs])
    if s.get('force'):
        info,tl=addforce(f,m,G,s['force'],lo2,hi2); print('force rows',len(info),'tolerance median %.1e max %.1e'%(np.median(tl),tl.max()),'core',nc,'->',len(f.core),flush=True)
    h=NT(f)
    print(name,'group',len(G),'shapes',f.n,h.ng,len(f.b),len(f.local),'build %.0f'%(time.monotonic()-t0),flush=True)
    best=-1e30
    for i in range(s.get('iters',70)):
        if Path(name+'.stop').exists(): break
        try: h.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=h.cost()
        if i%4==3 or i>30: print('%d %.0f pp %.7f dd %.7f gap %.1e %.1e %.1e'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2),flush=True)
        if r2<1e-4 and dd>best: best=dd; np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x)
        if r2<1e-6 and r1<1e-5 and (pp-dd<1e-6 or (pp-E0<-.0003 and pp-dd<.004*abs(pp-E0))): break
    mu,sd=means(f,h,lo2,hi2)
    np.savez(name+'.res.npz',best=best-E0,mean=mu,sd=sd,c=c,lo=lo2,hi=hi2,lam=s['lam'])
    d2=((mu-c)**2+sd**2).sum()
    print('RESULT %s bound-E0 %.6f  -> radius %.4f | pseudo delta2 %.4f (mean part %.4f) pseudo energy %.6f | time %s'%(name,best-E0,np.sqrt(max(0,(U-best)/s['lam'])) if s['lam'] else 0,d2,((mu-c)**2).sum(),pp-E0+s['lam']*d2,{k:round(v) for k,v in h.tm.items()}),flush=True)
    if s.get('force'):
        z=h.z[f.force[2]:]; y=z[::2]-z[1::2]; q=np.argsort(-abs(y))[:12]; print('largest multipliers',[(info[a],round(float(y[a]),4),'%.0e'%tl[a]) for a in q],'cost of tolerance %.5f'%float((np.abs(y)*tl).sum()))
    k=np.argsort(-np.abs(mu-c))[:8]; print('largest shifts',[(int(I[i]),int(J[i]),round(float(c[i]),3),round(float(mu[i]),3),round(float(sd[i]),3)) for i in k])
