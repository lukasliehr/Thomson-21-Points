"""gaps.py RUN WEIGHTS OUT : second round of the selection.  In the primal solution of a thinned run every moment that is not shared has several copies
(one in the triple blocks, one per rooted block, one per cluster).  The product of the usual weight and the spread of the copies predicts what sharing it would gain."""
from fam import *
name,wt,out=sys.argv[1:4]; both=len(sys.argv)>4;      # a fourth argument: rank the shared moments as well, by their coefficient in the dual solution times the median spread
s=json.loads(Path(name+'.spec').read_text()); m=make(s); x=np.load(name+'x.npy'); W0=np.load(wt); size=defaultdict(int); acc=np.zeros((len(m.rep),m.N3)); lab=defaultdict(list)
for t,T in enumerate(m.trip):
    q,z=m.of[T,(0,0,0)]
    for i in range(m.N3): acc[q,int(z[i])]+=W0[t,i]; lab[q,int(z[i])].append((t,i))
spread={}
def note(q,i,v): a=spread.setdefault((q,i),[v,v]); a[0]=min(a[0],v); a[1]=max(a[1],v)
for (q,i),v in m.V.items(): note(q,i,x[v])
for (r,c),v in m.RV.items(): note(*divmod(int(c),m.N3),x[v])
ED=list(itertools.combinations(range(4),2)); MM=mono(2*m.h,6); K={e:i for i,e in enumerate(MM)}
for c in m.cs:
    vs=c['verts']
    for T4 in itertools.combinations(range(4),3):
        T=tuple(vs[a] for a in T4); ax=[ED.index((T4[a],T4[b])) for a,b in AX]; q,z=m.of[T,(0,0,0)]
        for i,e in enumerate(m.E3):
            f=[0]*6; [f.__setitem__(ax[a],e[a]) for a in range(3)]; note(q,int(z[i]),x[c['base'][0]+K[tuple(f)]])
gain=np.zeros((len(m.rep),m.N3)); shared=0; R=[]; co=np.zeros(m.n)
if both:
    z=np.load(name+'.npy')
    for b in m.blocks:
        if b['kind']=='root': q_=slice(b['off'],b['off']+b['n']*(b['n']+1)//2); co+=m.A[q_].T@z[q_]
    med=np.median([b-a for (q,i),(a,b) in spread.items() if sum(v>0 for v in m.E3[i])>1 and max(m.E3[i])+min(m.E3[i])<=m.d and not m.matched(m.rep[q][0],m.E3[i])]); S_=[]
for (q,i),(a,b) in spread.items():
    e=m.E3[i]
    if sum(v>0 for v in e)<2 or max(e)+min(e)>m.d: continue
    if m.matched(m.rep[q][0],e): gain[q,i]=abs(co[m.V[q,i]])*med if both else 1e3+acc[q,i]; shared+=1; both and S_.append(gain[q,i]); assert b-a<1e-5,(m.rep[q],e,a,b)
    else: gain[q,i]=(b-a)*acc[q,i]; R.append((gain[q,i],b-a,acc[q,i]))
R=np.array(sorted(R,reverse=True)); print('shared',shared,'not shared',len(R),'predicted gains: total %.2e'%R[:,0].sum(),'best 10%% %.2e 20%% %.2e 30%% %.2e 50%% %.2e'%tuple(R[:int(f*len(R)),0].sum() for f in (.1,.2,.3,.5)),'median spread %.1e'%np.median(R[:,1]))
if both: S_=np.sort(S_); d_=np.sort(R[:,0])[::-1]; k_=int(np.searchsorted(-(S_[:len(d_)]-d_[:len(S_)]),0)) if False else sum(a<b for a,b in zip(S_,d_)); print('median spread %.1e; exchange of %d moments, predicted net gain %.2e'%(med,k_,d_[:k_].sum()-S_[:k_].sum()))
W=np.zeros_like(W0)
for (q,i),L in lab.items():
    for t,j in L: W[t,j]=gain[q,i]/len(L)
np.save(out,W)
