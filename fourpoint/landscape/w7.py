# minima of the remaining cells and of cell A with raised floors (exploration)
from w6 import *
task=sys.argv[1]; s=lambda a,b:slot[a,b]; out=[]
if task=='CC':
    for tau in (.50,.47): l,h=lo.copy(),hi.copy(); l[s(0,2)]=l[s(1,5)]=tau; r=run('none',0,20,l=l,h=h); out.append('both diagonals >= %.2f: %s'%(tau,'%.5f'%r[0][0] if r else 'none'))
if task=='floor':   # cost of a single low spoke in cell A as a function of its value
    tau=float(sys.argv[2]); e=tuple(map(int,sys.argv[3].split(',')))
    for th in map(float,sys.argv[4].split(',')): l,h=cell('A',tau); h[slot[e]]=th; r=run('none',0,45/len(sys.argv[4].split(',')),l=l,h=h); out.append('%.3f: %s'%(th,'%.5f'%r[0][0] if r else 'none'))
    out=['A(%.2f) %s '%(tau,e)+' '.join(out)]
if task=='two':   # two low spokes in cell A
    import itertools
    tau,th=float(sys.argv[2]),float(sys.argv[3]); SP=[k for e in ((8,14),(0,15),(6,15)) for k in sorted({im(e,p) for p in perms})]; seen=set(); res=[]
    PP=[(a,b) for a,b in itertools.combinations(SP,2)]; reps_=[]
    for a,b in PP:
        key=min(tuple(sorted((im((int(I[a]),int(J[a])),p),im((int(I[b]),int(J[b])),p)))) for p in perms)
        if key in seen: continue
        seen.add(key); reps_.append(key)
    part,parts=map(int,sys.argv[4].split('/'))
    for a,b in reps_[part::parts]:
        l,h=cell('A',tau); h[a]=min(h[a],th); h[b]=min(h[b],th); r=run('none',0,4,l=l,h=h); res.append((r[0][0] if r else 9,(int(I[a]),int(J[a])),(int(I[b]),int(J[b]))))
    res.sort(); out=['two spokes <= %.2f: %d orbits, lowest '%(th,len(reps_))+' '.join('%s%s %.4f'%(a,b,v) for v,a,b in res[:5])]
print(' | '.join(out),flush=True)
