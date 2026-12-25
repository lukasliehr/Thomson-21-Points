# for every orbit and side: the product value at which the minimum energy over the box D reaches a level (exploration)
from w5 import *
lev=float(sys.argv[1]); part,parts=map(int,sys.argv[2].split('/')); seen=set(); reps=[]
for k in range(210):
    o=sorted({slot[tuple(sorted((int(p[I[k]]),int(p[J[k]]))))] for p in perms})
    if o[0] in seen: continue
    seen.add(o[0]); reps.append((o[0],len(o)))
jobs=[(k,m,s) for k,m in reps for s in ('lo','hi')][part::parts]
for k,m,s in jobs:
    # bisection between the box end and the value at Z
    a,b=(lo[k],gZ[k]) if s=='lo' else (hi[k],gZ[k]); 
    def cost(v):
        l,h=lo.copy(),hi.copy()
        if s=='lo': h[k]=v
        else: l[k]=v
        if h[k]-l[k]<1e-3: h[k]=l[k]+1e-3
        r=run('none',0,2.2,l=l,h=h); return r[0][0] if r else 9
    ca=cost(a+(1e-3 if s=='lo' else -1e-3))
    if ca<lev: print('%d,%d x%d %s end %.3f cost there %.4f'%(I[k],J[k],m,s,a,ca),flush=True); continue
    for _ in range(4):
        c=(a+b)/2
        if cost(c)>=lev: a=c
        else: b=c
    print('%d,%d x%d %s level at %.3f (box end %.3f, Z %.3f)'%(I[k],J[k],m,s,a,lo[k] if s=='lo' else hi[k],gZ[k]),flush=True)
