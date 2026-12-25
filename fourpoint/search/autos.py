# automorphism groups of the 28 contact patterns (graph H plus the variable contacts), and what they do to Z and T
from fam import *
C=[(int(I[k]),int(J[k])) for k in range(210) if gZ[k]>.55]; assert len(C)==52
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
P8={tuple(p) for p in perm8}; pats=[q0+q for q0 in 'N10' for q in ('RR','RN','RS','RX','NN','NS','SS','NX','SX')]; T_=centres(); act_=lambda p,g:np.array([g[act(p,k)] for k in range(210)])
for f in pats:
    if f in ('1SX','0RR','0RN','0RS','0RX','0NS','0SS','0SX'): continue
    G=autos(graph(f)); ext=[p for p in G if tuple(p) not in P8]; dz=[np.linalg.norm(act_(p,gZ)-gZ) for p in G]; print(f,'edges',len(graph(f)),'automorphisms',len(G),'of the eight',len(G)-len(ext),'| Z fixed by',sum(d<1e-6 for d in dz),'images at',sorted({round(float(d),2) for d in dz if d>1e-6})[:3],'| T fixed by',{k:sum(np.linalg.norm(act_(p,v)-v)<1e-6 for p in G) for k,v in T_.items()},flush=True)
