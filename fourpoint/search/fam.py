"""fam.py NAME JSON : state-split four-point SDP for one contact pattern of the joint chart (numerical proposals only)
fam: string q0 q2 q3, q0 in N,1,0 (neither diagonal, 1-5, 0-2), q2 (7-16 against 11-17) and q3 (16-20 against 17-19) in R,N,S,X
keys: D,h,L,clusters,cuts,sub,box (single pairs, closed under the group), broken, outZ, outT, iters, target, mid, warm, lam, roots"""
from split import *
import snt
from run_split import env,perm8,Z,gZ,key,STAR,ROOT,BASE,scanlist
SIG=[0,4,15,8,1,18,13,19,3,10,9,20,14,6,12,2,17,16,5,7,11]; OP={(6,7):(8,17),(6,20):(10,17),(7,16):(11,17),(16,20):(17,19)}
s2=lambda a,b:int(SLOT[a,b]); act=lambda p,k:int(SLOT[p[I[k]],p[J[k]]]); mul=lambda a,b:[a[b[i]] for i in range(21)]
def patternbox(fam,lo,hi,c=.44):
    q0,q2,q3=fam
    def quad(e,s):
        k,o=s2(*e),s2(*OP[e])
        if s=='R': lo[k]=max(lo[k],c); hi[o]=min(hi[o],c)
        if s=='r': lo[k]=max(lo[k],c); hi[o]=min(hi[o],.5)      # ring contact, spoke at most .5: contains R and X
        if s=='N': hi[k]=min(hi[k],c); hi[o]=min(hi[o],c)
        if s=='S': hi[k]=min(hi[k],c); lo[o]=max(lo[o],c)
        if s=='L': hi[k]=min(hi[k],c)      # ring pair not a contact, spoke free: contains N and S
        if s=='X': lo[k]=lo[o]=c; hi[k]=hi[o]=.5
    f_='r' if 'r' in (q2,q3) else 'R'; quad((6,7),f_); quad((6,20),f_); quad((7,16),q2); quad((16,20),q3); a,b=s2(0,2),s2(1,5)
    if q0=='N': hi[a]=min(hi[a],c); hi[b]=min(hi[b],c)
    if q0=='1': lo[b]=max(lo[b],c); hi[a]=min(hi[a],c)
    if q0=='0': lo[a]=max(lo[a],c); hi[b]=min(hi[b],c)
    return lo,hi
def stab(lo,hi):
    c=[list(map(int,p)) for p in perm8]; c+=[mul(p,SIG) for p in c]; ok=[p for p in c if all(abs(lo[act(p,k)]-lo[k])<1e-9 and abs(hi[act(p,k)]-hi[k])<1e-9 for k in range(210))]; S={tuple(p) for p in ok}
    # closed under products?
    G={tuple(range(21))}; ch=True
    while ch: N={tuple(mul(a,b)) for a in G|S for b in G|S}|G; ch=len(N)>len(G); G=N
    assert len(G)<=16; return [list(p) for p in sorted(G)]
def symmetrise(lo,hi,G):
    for p in G:
        for k in range(210): j=act(p,k); lo[j]=lo[k]=max(lo[j],lo[k]); hi[j]=hi[k]=min(hi[j],hi[k])
    return lo,hi
def centres():
    """products of the relabelled copies of T near Z, named by their two equal largest changed pairs, e.g. '0-2|0-15'"""
    X=np.loadtxt(BASE/'push/stationary/second.txt'); X/=np.linalg.norm(X,axis=1)[:,None]; q=json.loads((ROOT/'tball/perms.json').read_text()); out={}
    for w in q:
        g_=(X[w]@X[w].T)[I,J]
        if np.linalg.norm(g_-gZ)<.75:
            a=[(i,j) for i,j in ((0,2),(1,5)) if g_[s2(i,j)]>.5]; c=[(i,j) for i,j in ((0,15),(2,13),(1,14),(5,12)) if g_[s2(i,j)]<.55]
            if len(a)==1 and len(c)==1: out['%d-%d|%d-%d'%(a[0]+c[0])]=g_
    return out
C=[(int(I[k]),int(J[k])) for k in range(210) if gZ[k]>.55]
FILES={'saddle':BASE/'bridge/saddle.txt','second':BASE/'push/stationary/second.txt','W1':ROOT/'tball/push/stationary/W1.txt','W2':ROOT/'tball/push/stationary/W2.txt',**{'V%d'%i:ROOT/('tball/push/stationary/V%d.txt'%i) for i in range(1,7)}}
def images(table,lo,hi):
    """distinct relabelled copies of a table, sorted by how much their products violate the box: (violation, relabelling, products)"""
    X=np.loadtxt(FILES[table]); X/=np.linalg.norm(X,axis=1)[:,None]; out=[]
    for w in json.loads((ROOT/'tball/perms.json').read_text()):
        g_=(X[w]@X[w].T)[I,J]; v=float((np.maximum(lo-g_,0)+np.maximum(g_-hi,0)).sum())
        if not any(np.linalg.norm(g_-o[2])<1e-7 for o in out): out.append((v,w,g_))
    return sorted(out,key=lambda o:(round(o[0],6),o[1]))
def graph(f):
    E=set(C)|{(6,7),(6,20)}; q0,q2,q3=f
    if q0=='1': E.add((1,5))
    if q0=='0': E.add((0,2))
    for s,r,o in ((q2,(7,16),(11,17)),(q3,(16,20),(17,19))):
        if s in 'RX': E.add(r)
        if s in 'SX': E.add(o)
    return E
def autos(E):
    A=np.zeros((21,21),int)
    for a,b in E: A[a,b]=A[b,a]=1
    col=A.sum(1)
    for _ in range(6): sig=[(col[v],tuple(sorted(col[w] for w in np.where(A[v])[0]))) for v in range(21)]; m_={x:i for i,x in enumerate(sorted(set(sig)))}; col=np.array([m_[x] for x in sig])
    order=[]; left=set(range(21))
    while left: v=max(left,key=lambda v:(A[v][order].sum() if order else 0,-np.sum(col==col[v]))); order.append(v); left.remove(v)
    out=[]
    def rec(i,p):
        if i==21: out.append([p[v] for v in range(21)]); return
        v=order[i]
        for w in range(21):
            if w in p.values() or col[w]!=col[v]: continue
            if all(A[v,u]==A[w,p[u]] for u in order[:i]): p[v]=w; rec(i+1,p); del p[v]
    rec(0,{}); return out
def make(s):
    lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915); lo,hi=patternbox(s['fam'],lo,hi)
    if s.get('sym') or s.get('hull'):      # all automorphisms of the contact graph; the cell is the hull of the images of the box ('hull': same box, but no symmetry is used)
        G=autos(graph(s['fam'].replace('r','R'))); lo=np.min([[lo[act(p,k)] for k in range(210)] for p in G],0); hi=np.max([[hi[act(p,k)] for k in range(210)] for p in G],0)
    if not s.get('sym'):
        for e,(a_,b_) in s.get('pin',{}).items(): k=key(e); lo[k]=max(lo[k],a_); hi[k]=min(hi[k],b_)      # intervals of single pairs, applied before the symmetry group is determined
        G=[list(range(21))] if s.get('hull') else stab(lo,hi)
    for e,(a,b) in s.get('box',{}).items():
        for p in G: k=act(p,key(e)); lo[k]=max(lo[k],a); hi[k]=min(hi[k],b)
    orb=lambda k:sorted({act(p,k) for p in G}); ex={}; lam=s.get('lam',0.); c=np.array([gZ[orb(k)].mean() for k in range(210)])
    if lam:
        for k in range(210):
            if orb(k)[0]==k: ex[k]=np.array([-lam*c[k]**2,2*lam*c[k],-lam])
    cl=[]; seen=set()
    for q in s.get('clusters',[]):
        for v in (scanlist(q) if isinstance(q,str) and ':' in q else STAR[q] if isinstance(q,str) else [q]):
            for p in (perm8 if isinstance(q,str) else [list(range(21))]):
                w=tuple(sorted(p[a] for a in v)); r=min(tuple(sorted(g[a] for a in w)) for g in G)
                if r not in seen: seen.add(r); cl.append(r)
    cons=[]; sub={key(e):list(v) for e,v in s.get('sub',{}).items()}; cuts={key(e):v for e,v in s.get('cuts',{}).items()}
    if s.get('outZ'): cons.append(dict(terms=[(len(orb(k)),k,[c[k]**2,-2*c[k],1.]) for k in range(210) if orb(k)[0]==k],ge=s['outZ']**2,name='outZ'))
    info=[]
    for q_,(table,k_,r) in enumerate(s.get('balls',[])):       # outside the ball of radius r (product distance) about the k_-th copy; averaged over the group
        v,w,c_=images(table,lo,hi)[k_]; im_=[]
        for p in G:
            wp=[w[p[i]] for i in range(21)]; cp_=np.array([c_[act(p,k)] for k in range(210)])
            hit=[o for o in im_ if np.linalg.norm(o[2]-cp_)<1e-7]
            if hit: hit[0][1]+=1
            else: im_.append([wp,1,cp_])
        cons.append(dict(terms=[(len(orb(k)),k,[float((c_[orb(k)]**2).mean()),-2*float(c_[orb(k)].mean()),1.]) for k in range(210) if orb(k)[0]==k],ge=r**2,name='%s#%d'%(table,k_))); info.append(dict(table=table,radius=r,copies=[[o[0],o[1],len(G)] for o in im_])); print('ball',table,k_,'violation of the box %.3f'%v,'images under the group',len(im_),'distance from Z %.2f'%np.linalg.norm(c_-gZ),flush=True)
    if s.get('outT'):
        T_=centres()
        for nm,r in s['outT']: ct=T_[nm]; cons.append(dict(terms=[(len(orb(k)),k,[float((ct[orb(k)]**2).mean()),-2*float(ct[orb(k)].mean()),1.]) for k in range(210) if orb(k)[0]==k],ge=r**2,name='outT '+nm))
    if s.get('broken'): cons.append(dict(terms=[(len(orb(key(e))),key(e),('lo',v)) for e,v in s['broken']],ge=1.,name='broken')); [sub.setdefault(key(e),[]).append(v) for e,v in s['broken'] if v not in cuts.get(key(e),[]) and v not in sub.get(key(e),[])]
    print('pattern',s['fam'],'group order',len(G),'pair orbits',len({orb(k)[0] for k in range(210)}),'clusters',len(cl),flush=True)
    m_=Model(s.get('D',6),lo,hi,G,cuts,ex,cl,s.get('h',3),s.get('hyps',()),roots=s.get('roots',True),L=s.get('L',12),sub=sub,cons=cons,caps=s.get('caps'),match=s.get('match','all'),thin=(lambda t:dict(drop=json.loads(Path(t).read_text())) if isinstance(t,str) else dict(table=t[0],frac=t[1]) if isinstance(t,list) else t)(s.get('thin')))
    m_.ballinfo=info; m_.cellgroup=[list(map(int,p)) for p in G]; return m_
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2]); Path(name+'.spec').write_text(json.dumps(s)); m=make(s); Path(name+'.balls').write_text(json.dumps(m.ballinfo)); Path(name+'.group').write_text(json.dumps(m.cellgroup)); snt.solve(name,m,s)
