"""consistency test of split.py at real configurations"""
from split import *
import json
BASE=Path.home()/'thomson21-finish.uF4MuBsW/base/Thomson21-bend'; env=np.array(json.loads((BASE/'flux/live.json').read_text())['envelope'],float)/1e6; perm8=json.loads((BASE/'bend/live.json').read_text())['permutations']; Z=np.loadtxt(BASE/'bridge/saddle.txt'); Z/=np.linalg.norm(Z,axis=1)[:,None]; lo,hi=env[:,0],np.minimum(env[:,1],.7915); k=lambda a,b:int(SLOT[a,b])
D=int(sys.argv[1]); cuts={k(8,14):[.55],k(3,12):[.6],k(0,15):[.53],k(6,15):[.55],k(6,7):[.42],k(0,2):[.42],k(8,17):[.42]} if sys.argv[2]=='1' else {}
cl=[(0,4,10,15),(6,7,10,12)] if len(sys.argv)>3 else []
m=Model(D,lo,hi,perm8,cuts,clusters=cl,h=3); rng=np.random.default_rng(1)
for tr in range(3):
    while True:
        Y=Z+rng.normal(size=Z.shape)*(.03*tr); Y/=np.linalg.norm(Y,axis=1)[:,None]; t=(Y@Y.T)[I,J]
        if (t>=lo).all() and (t<=hi).all(): break
    x=m.real(Y); s=m.A@x+m.b; worst=defaultdict(float)
    for b in m.blocks:
        N=b['n']; S=np.zeros((N,N)); a,c=np.tril_indices(N); v=s[b['off']:b['off']+len(a)]*np.where(a==c,1.,1/S2); S[a,c]=S[c,a]=v; worst[b['kind']]=min(worst[b['kind']],np.linalg.eigvalsh(S)[0])
    e=((2-2*t)**-.5).sum(); eq=max([np.abs(sum(p['R'].T[:, :].T@x[p['vars']] if False else np.bincount(p['rows'],weights=p['R']@x[p['vars']],minlength=q['me']) for p in q['pieces'])+q['Rc']@x[q['cv']]+q['rho']).max() for q in m.cs]+[0.]); print('trial',tr,'energy %.9f model %.9f'%(e,m.f0+m.c@x),'smallest eigenvalues',{a:'%.1e'%b for a,b in worst.items()},'matching residual %.1e'%eq,'broken',int((t[[k(8,14)]]<.55).sum()),flush=True)
