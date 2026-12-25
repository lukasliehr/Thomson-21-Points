"""wtable.py OUT NAME... : weight of every labelled triple moment, averaged over finished dual solutions (each normalised to total weight 1)"""
from fam import *
out=sys.argv[1]; tot=None
for name in sys.argv[2:]:
    s=json.loads(Path(name+'.spec').read_text()); m=make(s); z=np.load(name+'.npy'); g=np.zeros(m.n); c=np.zeros(m.n)
    for b in m.blocks:
        q=slice(b['off'],b['off']+b['n']*(b['n']+1)//2)
        if b['kind']=='root': g+=m.A[q].T@z[q]
        if b['kind']=='trip': c+=m.A[q].T@z[q]
    size=defaultdict(int); W=np.zeros((len(m.trip),m.N3))
    for (T,_),(q,zz) in m.of.items():
        for i in range(m.N3): size[q,int(zz[i])]+=1
    for t,T in enumerate(m.trip):
        q,zz=m.of[T,(0,0,0)]
        for i,e in enumerate(m.E3):
            if sum(v>0 for v in e)<2 or max(e)+min(e)>m.d: continue
            v=m.V[q,int(zz[i])]; W[t,i]=max(abs(g[v]),abs(c[v]))/size[q,int(zz[i])]
    print(name,'total weight',W.sum()); W/=W.sum(); tot=W if tot is None else tot+W
np.save(out,tot/len(sys.argv[2:])); w=np.sort(tot[tot>0]); print('moments',len(w),[('%d%%'%(100*f),'%.2f%%'%(100*w[:int(f*len(w))].sum()/w.sum())) for f in (.3,.4,.5,.6,.7,.8)])
