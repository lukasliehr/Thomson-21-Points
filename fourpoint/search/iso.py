# isomorphism classes among the contact patterns, with one isomorphism between members
from fam import *
def iso(E1,E2):
    A=np.zeros((21,21),int); B=np.zeros((21,21),int)
    for a,b in E1: A[a,b]=A[b,a]=1
    for a,b in E2: B[a,b]=B[b,a]=1
    ca,cb=A.sum(1),B.sum(1)
    for _ in range(6):
        sa=[(ca[v],tuple(sorted(ca[w] for w in np.where(A[v])[0]))) for v in range(21)]; sb=[(cb[v],tuple(sorted(cb[w] for w in np.where(B[v])[0]))) for v in range(21)]; m_={x:i for i,x in enumerate(sorted(set(sa)|set(sb)))}; ca=np.array([m_[x] for x in sa]); cb=np.array([m_[x] for x in sb])
    if sorted(ca)!=sorted(cb): return None
    order=[]; left=set(range(21))
    while left: v=max(left,key=lambda v:(A[v][order].sum() if order else 0,-np.sum(ca==ca[v]))); order.append(v); left.remove(v)
    def rec(i,p):
        if i==21: return [p[v] for v in range(21)]
        v=order[i]
        for w in range(21):
            if w in p.values() or cb[w]!=ca[v]: continue
            if all(A[v,u]==B[w,p[u]] for u in order[:i]):
                p[v]=w; r=rec(i+1,p)
                if r: return r
                del p[v]
        return None
    return rec(0,{})
pats=['NRR','NRN','NRS','NRX','NNN','NNS','NSS','NNX','NSX','1RR','1RN','1RS','1RX','1NN','1NS','1SS','1NX','0NN','0NX','0NS','0SS']; cl=[]
for f in pats:
    for c in cl:
        p=iso(graph(f),graph(c[0][0]))
        if p: c.append((f,p)); break
    else: cl.append([(f,None)])
for c in cl: print([x[0] for x in c],'' if len(c)==1 else 'map to the first: %s'%c[1][1])
