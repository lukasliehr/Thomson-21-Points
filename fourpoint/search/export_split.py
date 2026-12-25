"""export_split.py NAME MODULE [bits] : rational certificate (check16 format plus four-point clusters) from a run of run_split.py / fam.py without state cuts, checked by check4.py"""
import sys,os,gzip,lzma,importlib
from split import *
from fractions import Fraction as Fr
from math import isqrt
import check4,check16
check16.use_gmpy2()
def smat(v,k): M=np.zeros((k,k)); a,b=np.tril_indices(k); M[a,b]=v*np.where(a==b,1.,1/S2); return M+np.tril(M,-1).T
def fac(M,drop=1e-15):
    w,V=np.linalg.eigh((M+M.T)/2); k=w>max(w[-1],0)*drop
    return V[:,k]*np.sqrt(w[k]) if k.any() and w[-1]>0 else np.zeros((len(M),0))
dy=lambda M,b:dict(e=int(b),m=[[int(v) for v in r] for r in np.rint(np.asarray(M,float)*2.**b).astype(object)])
back=lambda M,b:np.rint(np.asarray(M,float)*2.**b)*2.**-b
lamq=lambda M:Fr(round(float(M[0,0])*2**40),2**40) if float(M[0,0])>1e-7 else Fr(0)      # unused balls are dropped
def run(name,modname,bits=46):
    t0=time.time(); mod=importlib.import_module(modname); s=json.loads(Path(name+'.spec').read_text()); m=mod.make(s); z=np.load(name+'.npy'); assert all(v==1 for v in m.ns) and all(len(m.fine[k][0])==1 for k in m.fine),'state cuts are not supported'
    D,d,Dm=m.D,m.d,m.Dm; G=m.G; ng=len(G); K=defaultdict(list)
    for b in m.blocks: K[b['kind']].append(smat(z[b['off']:b['off']+b['n']*(b['n']+1)//2],b['n']))
    inv=lambda p:[p.index(i) for i in range(21)]
    # rooted blocks for every root
    reps=sorted({min(p[r] for p in G) for r in range(21)}); F={}; it=iter(K['root'])
    for r in reps:
        for k in range(d+1):
            Zb=next(it); feats,fs=m.rootf[r,k]; fs=np.array([v/21 if f[0]=='g' else v for v,f in zip(fs,feats)]); Zb=Zb*fs[:,None]*fs[None,:]     # the checker's global feature is one for each of the 21 points
            for p in G:
                r2=p[r]; f2=[('g',0) if j=='g' else (p[j],a) for j,_,a in feats]; key=(r2,k)
                if key not in F: F[key]=[sorted(f2,key=lambda v:(-1,0) if v[0]=='g' else v),None]; F[key][1]=np.zeros((len(f2),)*2)
                o=[f2.index(f) for f in F[key][0]]; F[key][1]+=Zb[np.ix_(o,o)]/ng
    Y={k:fac(v[1]) for k,v in F.items()}; Y={k:back(v,bits) for k,v in Y.items()}
    # two-point terms
    Zn=[]
    for q,M in enumerate(K['zonal'],1): A_=sum(M[np.ix_(inv(p),inv(p))] for p in G)/ng; Zn.append(back(fac(A_),bits))
    # squares on triples
    ex={b:mono(b,3) for b in range(d+1)}; Tz={}; it=iter(K['trip'])
    for q,(T,_) in enumerate(m.rep):
        bl=[(next(it),w,deg) for w,deg in [('one',d)]+[('bp%d'%a,d-1) for a in range(3)]+[('det',(D-3)//2)]]; k=m.slots[T]; t=[m.tpoly(k[a],0,3,a) for a in range(3)]; one={(0,0,0):1.}; det=padd((1,one),(2,pmul(pmul(t[0],t[1]),t[2])),*[(-1,pmul(x,x)) for x in t]); sc=1/sum(abs(v) for v in det.values())
        for p in G:
            L=[p[v] for v in T]; U_=tuple(sorted(L)); dst=[(U_[a],U_[b]) for a,b in AX]; ax=[dst.index(tuple(sorted((L[a],L[b])))) for a,b in AX]; tz=Tz.setdefault(U_,{})
            for M,w,deg in bl:
                E=ex[deg]; nr=np.array([nrm(e) for e in E]); M2=M*nr[:,None]*nr[None,:]*(sc if w=='det' else 1.); w2=w if w in('one','det') else 'bp%d'%ax[int(w[2])]; pos={e:i for i,e in enumerate(E)}; o=[]
                for e in E: f=[e[ax[a]] for a in range(3)]; o.append(pos[tuple(f)])          # new exponent e at axis ax[a] comes from old axis a
                tz.setdefault((w2,deg),np.zeros((len(E),)*2)); tz[w2,deg]+=M2[np.ix_(o,o)]/ng
    Uz={T:{w:back(fac(M),bits) for w,M in v.items()} for T,v in Tz.items()}
    # clusters
    it=iter(K['clus']); cl=[]
    for c in m.cs:
        t,mins=c['polys'][0]; kinds=[('one',m.h,1.)]+[(['box',a],m.h-1,1.) for a in range(6)]+[(['minor',list(T)],(2*m.h-3)//2,1/sum(abs(v) for v in P.values())) for T,P in zip(itertools.combinations(range(4),3),mins)]; bl=[]
        for w,deg,sc in kinds: M=next(it); E=mono(deg,6); assert E==check4.basis(deg); f=fac(M*sc); bl.append(dict(w=w,deg=deg,F=dy((f*np.array([nrm(e) for e in E])[:,None]).T,bits)))
        cl.append(dict(v=[int(v) for v in c['verts']],h=int(m.h),blocks=bl,q=None))
    assert next(it,None) is None
    q=lambda x:Fr(round(x*10**6),10**6); lo=[q(v) for v in m.lo]; hi=[q(v) for v in m.hi]; assert max(abs(float(a)-b) for a,b in zip(lo+hi,list(m.lo)+list(m.hi)))<1e-12
    obj=dict(format='four-point-clusters-1',permutations=[list(map(int,p)) for p in G],clusters=cl); acc={}; loss=0.
    if cl:
        from export4q import multipliers
        pair={PAIRS[k]:dict(mid=check16.Q(((lo[k]+hi[k])/2).numerator,((lo[k]+hi[k])/2).denominator),rad=check16.Q(((hi[k]-lo[k])/2).numerator,((hi[k]-lo[k])/2).denominator)) for k in range(210)}
        for rec,H,l,_ in multipliers(obj,pair,bits,int(os.environ.get('NTHREAD','4'))): loss+=float(l); check4.images(rec['v'],H,G,acc)
    # added polynomials
    extra=[[Fr(0)]*3 for _ in range(210)]; lamsum=[]
    for c,M in zip(m.cons,K['cons']):
        lam=lamq(M); lamsum.append((c.get('name'),float(lam),c['ge']))
        for mult,k,a in c['terms']:
            assert not isinstance(a[0],str); q3=[Fr(round(float(v)*2**46),2**46) for v in a]
            for j in range(210):
                if m.orb[j]==m.orb[k]: extra[j]=[x-lam*y for x,y in zip(extra[j],q3)]
    for k,pol in m.extra.items():
        for j in range(210):
            if m.orb[j]==m.orb[k]: pol=list(pol)+[0.]*(3-len(pol)); extra[j]=[x+Fr(float(v)) for x,v in zip(extra[j],pol)]
    # shares: univariate parts of the triple polynomials
    xs=np.cos((np.arange(D+1)+.5)*np.pi/(D+1)); XX=np.array(list(itertools.product(xs,repeat=3))); vand=lambda X:np.prod([CH.chebvander(X[:,a],D)[:,[e[a] for e in m.E3]] for a in range(3)],0); X=XX[np.sort(la.qr((vand(XX)*np.array([nrm(e) for e in m.E3])).T,pivoting=True,mode='economic')[2][:m.N3])]; Vi=np.linalg.inv(vand(X)); TX=[CH.chebvander(X[:,a],D) for a in range(3)]
    B3={dg:np.array([[TX[0][i,e[0]]*TX[1][i,e[1]]*TX[2][i,e[2]] for e in ex[dg]] for i in range(len(X))]) for dg in ex}; mid,rad=(m.lo+m.hi)/2,(m.hi-m.lo)/2; share=defaultdict(dict); mix=0.; FF={k:(v[0],Y[k]@Y[k].T) for k,v in F.items()}; ix={k:{f:i for i,f in enumerate(v[0])} for k,v in FF.items()}
    for T in m.trip:
        k=[int(SLOT[T[a],T[b]]) for a,b in AX]; t=[mid[k[a]]+rad[k[a]]*X[:,a] for a in range(3)]; val=np.zeros(len(X))
        for (r,a1,j,a2,l,a3) in ((T[0],0,T[1],1,T[2],2),(T[1],0,T[0],2,T[2],1),(T[2],1,T[0],2,T[1],0)):
            u,v,w=t[a1],t[a2],t[a3]; A_=w-u*v; W_=(1-u*u)*(1-v*v); Q=[np.ones_like(u),A_]
            for kk in range(2,d+1): Q.append(2*A_*Q[-1]-W_*Q[-2])
            for kk in range(d+1):
                fe,M=FF[r,kk]; g0=[(ix[r,kk]['g',0],0)] if ('g',0) in ix[r,kk] else []; I1=g0+[(ix[r,kk][j,a],a) for a in range(d+1) if (j,a) in ix[r,kk]]; I2=g0+[(ix[r,kk][l,a],a) for a in range(d+1) if (l,a) in ix[r,kk]]
                val+=2*Q[kk]*np.einsum('pa,ab,pb->p',TX[a1][:,[a for _,a in I1]],M[np.ix_([i for i,_ in I1],[i for i,_ in I2])],TX[a2][:,[a for _,a in I2]])
        for (w,dg),U_ in Uz[T].items(): sg=((B3[dg]@U_)**2).sum(1); val+=sg*(1. if w=='one' else 1+2*t[0]*t[1]*t[2]-t[0]**2-t[1]**2-t[2]**2 if w=='det' else 1-X[:,int(w[2])]**2)
        co=Vi@val
        for e,c in acc.get(T,{}).items(): co[m.i3[e]]+=float(c)
        for i,e in enumerate(m.E3):
            nz=[a for a in range(3) if e[a]]
            if len(nz)==1: share[PAIRS[k[nz[0]]]].setdefault(T[2-nz[0]],np.zeros(D+1))[e[nz[0]]]+=co[i]
            elif len(nz)>1: mix+=abs(co[i])
    print('mixed residual %.2e, cluster remainder %.2e, %.0fs'%(mix,loss,time.time()-t0),flush=True)
    # pair records and the constants of the pair functions
    recs=[]; it=iter(K['pair']); rep_=sorted(set(m.orb.tolist())); pm={}
    for k in rep_: pm[k]=(next(it)/int((m.orb==k).sum()),next(it)/int((m.orb==k).sum()))
    nd=np.array([1.]+[S2]*Dm); xi=np.cos((np.arange(60)+.5)*np.pi/60); err=0.; grid=2**60
    for k in range(210):
        a,b=PAIRS[k]; ko=int(m.orb[k]); V=[back(fac(M*nd[:,None]*nd[None,:]),bits) for M in pm[ko]]; s0=Fr(isqrt(int((2-2*hi[k])*grid*grid)),grid); s1=Fr(isqrt(int((2-2*lo[k])*grid*grid))+1,grid); f0,f1=float(s0),float(s1); sch=(f0+f1)/2+(f1-f0)/2*xi; tt=1-sch**2/2; x=(tt-mid[k])/rad[k]; ph=CH.chebvander(xi,Dm); tgt=(1-(1+xi)*((ph@V[0])**2).sum(1)-(1-xi)*((ph@V[1])**2).sum(1))/sch
        Kf=sum(CH.chebval(x,v) for v in share[a,b].values()); Tx=CH.chebvander(x,d)
        for r,j in ((a,b),(b,a)):
            for kk in range(d+1): fe,M=FF[r,kk]; I1=([(ix[r,kk]['g',0],0)] if ('g',0) in ix[r,kk] else [])+[(ix[r,kk][j,q_],q_) for q_ in range(d+1) if (j,q_) in ix[r,kk]]; Tv=Tx[:,[q_ for _,q_ in I1]]; i1=[i for i,_ in I1]; Kf=Kf+(1-tt*tt)**kk*np.einsum('pa,ab,pb->p',Tv,M[np.ix_(i1,i1)],Tv)
            fe,M=FF[r,0]; I1=[(ix[r,0]['g',0],0)]+[(ix[r,0][j,q_],q_) for q_ in range(1,d+1)]; Kf=Kf+2*Tx[:,[q_ for _,q_ in I1]]@M[ix[r,0]['g',0],[i for i,_ in I1]]
        Kf=Kf-sum(float(c)*tt**i for i,c in enumerate(extra[k]))+2*sum((V_[a]@V_[b])*np.polynomial.legendre.legval(tt,[0]*q_+[1]) for q_,V_ in enumerate(Zn,1)); w=tgt-Kf; kap=float(np.mean(w)); err=max(err,np.abs(w-kap).max())
        for v in share[a,b].values(): v[0]+=kap/19
        recs.append(dict(a=a,b=b,lo=str(lo[k]),hi=str(hi[k]),extra=[str(v) for v in extra[k]] if any(extra[k]) else [],s0=str(s0),s1=str(s1),shares={str(c):dict(e=52,c=[int(q_) for q_ in np.rint(v*2.**52).astype(object)]) for c,v in share[a,b].items()},minor=dict(lo=dy(V[0],bits),hi=dy(V[1],bits))))
    cert=dict(format=check16.FORMAT,name=name,N=21,class_sizes=[1]*21,pairs=recs,roots=[dict(a=r,k=k,feats=[['g'] if f[0]=='g' else [int(f[0]),int(f[1])] for f in v[0]],Y=dy(Y[r,k],bits)) for (r,k),v in sorted(F.items())],zonal=[dict(n=q_,V=dy(V_,bits)) for q_,V_ in enumerate(Zn,1)],triples=[dict(t=list(T),blocks=[dict(w=w,deg=dg,U=dy(U_,bits)) for (w,dg),U_ in v.items() if U_.shape[1]]) for T,v in sorted(Uz.items())])
    print('largest variation of a pair function %.1e'%err,flush=True)
    with gzip.open(name+'.cert.json.gz','wt',compresslevel=4) as f: json.dump(cert,f,separators=(',',':'))
    with lzma.open(name+'.clusters.json.xz','wt',preset=2) as f: json.dump(obj,f,separators=(',',':'))
    ct=check16.Cert(json.loads(gzip.decompress(Path(name+'.cert.json.gz').read_bytes()))); r=check4.verify(ct,json.loads(lzma.open(name+'.clusters.json.xz').read()),jobs=int(os.environ.get('NTHREAD','4'))); print({a:float(b) for a,b in r.items()}); Bd=float(r['bound']); print('constraints',lamsum)
    if getattr(m,'ballinfo',None):      # entries for certificates/cells.json
        out=[]
        for (nm_,_,_),b,M in zip(lamsum,m.ballinfo,K['cons']):
            lam=lamq(M)
            for w,c1,c2 in b['copies']: out.append(dict(table=b['table'],relabel=w,radius=str(b['radius']),**{'lambda':str(lam*c1/c2)}))
        Path(name+'.manifest.json').write_text(json.dumps(out))
    tot=Bd+sum(l*g_ for _,l,g_ in lamsum); print('VERIFIED B %.9f ; B + sum lambda*threshold - U = %.9f ; time %.0fs'%(Bd,tot-167.6416224,time.time()-t0))
if __name__=='__main__': run(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 46)
