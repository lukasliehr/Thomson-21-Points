"""consistency of the thinned model: moments of a real configuration satisfy every matching condition and give the right energy and positive blocks"""
from fam import *
m=make(json.loads(sys.argv[1])); lo,hi=m.lo,m.hi; rng=np.random.default_rng(0); n_=0; print('private copies in rooted blocks',len(m.RV),'names',len(m.names),m.n)
for tr in range(20000):
    Y=Z+rng.normal(size=Z.shape)*.02; Y/=np.linalg.norm(Y,axis=1)[:,None]; t=(Y@Y.T)[I,J]
    if (t<lo).any() or (t>hi).any(): continue
    x=m.real(Y); assert np.isfinite(x).all(); s_=m.A@x+m.b; worst=0; vio=0
    for b in m.blocks: M=np.zeros((b['n'],)*2); a,c=np.tril_indices(b['n']); M[a,c]=s_[b['off']:b['off']+len(a)]*np.where(a==c,1,2**-.5); M=M+np.tril(M,-1).T; w=np.linalg.eigvalsh(M); worst=min(worst,w[0]/max(1e-9,abs(w[-1])))
    for c in m.cs:
        e=c['Rc']@x[c['cv']]+c['rho']
        for q in c['pieces']: e[q['rows']]+=q['R']@x[q['vars']]
        vio=max(vio,np.abs(e).max())
    print('energy error %.1e, most negative relative eigenvalue %.1e, matching error %.1e'%(m.f0+m.c@x-(1/np.sqrt(2-2*t)).sum(),worst,vio)); n_+=1
    if n_>1: break
