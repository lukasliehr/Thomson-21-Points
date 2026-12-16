"""One exact lower bound on all completions of a fixed triangulation.
The optimizer only supplies nonnegative multipliers on necessary inequalities.
"""
import numpy as np
from itertools import combinations
from fractions import Fraction as Q
def bound(E,loc,faces,prices,promotion,opp,ip,jp,base,scale,gap=None):
    # A variable is an unmarked pair of faces, marked pair, or pentagon.
    # Its cost is an integer in units 1/scale. E lists pairs indexing edges.
    inc=[list(np.where(loc==e)[0]) for e in range(57)]
    assert all(len(row)==2 for row in inc)
    pieces=[([e],False) for e in range(57)]+[([e],True) for e in range(57)]
    pieces+=[([a,b],False)for row in loc for a,b in combinations(row,2)]
    price=[];cols=[]
    deg=np.bincount(np.r_[ip[E],jp[E]],minlength=21)
    for es,mark in pieces:
        pent=int(len(es)==2)
        q=int(mark);d=len(es)
        fc=np.zeros(38,dtype=int);dt=np.zeros(21,dtype=int)
        for e in es:
            fc[inc[e]]=1
            r=opp[e] if mark else E[e]
            dt[[ip[r],jp[r]]]+=1 if mark else -1
        assert sum(fc)==d+1
        if mark:price.append(int(promotion[opp[es[0]]]))
        else:
            amount=0
            for i in np.flatnonzero(fc):
                mask=sum(1<<j for j,e in enumerate(loc[i])if e in es)
                amount+=prices[i][mask]
            price.append(amount)
        cols.append(np.r_[d,d+q,q+pent,pent,fc,dt,-dt])
    C=np.asarray(cols,dtype=int).T
    b=np.r_[7,10,5,1,np.ones(38,dtype=int),7-deg,deg-4]
    # At any vertex the absolute distance to [5,6] sums to V.
    # Use a nonnegative slack for each, and enforce sum of slacks <=8.
    nc=len(cols)
    C=np.pad(C,((0,43),(0,21)))
    b=np.r_[b,6-deg,deg-5,8]
    C[-43:-1,:nc]=C[-85:-43,:nc]
    C[-43:-1,nc:]=-np.tile(np.eye(21,dtype=int),(2,1))
    C[-1,nc:]=1
    price.extend([0]*21)
    if gap:
        # G is a subgraph of T plus the pairs opposite edges, and each
        # promoted pair can create <= 4 new zero-common exceptions per end.
        plus=np.zeros((21,21),dtype=int)
        for e in [*E,*opp]:
            a,c=ip[e],jp[e]
            plus[a,c]=plus[c,a]=1
        g=len(gap)
        b=np.r_[b,np.zeros(g+1,dtype=int)]
        C=np.pad(C,((0,g+1),(0,g)))
        C[-1,57:114]=-8
        C[-1,-g:]=1
        C[-g-1:-1,-g:]=np.eye(g,dtype=int)
        for j,(pair,value) in enumerate(gap.items()):
            # x_j=1 allows losing the tight (.11) upper bound for this pair.
            u,v=ip[pair],jp[pair]
            for t,e in enumerate(opp):
                a,c=ip[e],jp[e]
                if (a==u and plus[c,v]) or (c==u and plus[a,v]) or (a==v and plus[c,u]) or (c==v and plus[a,u]):
                    C[-g-1+j,57+t]=-1
            base+=Q(value,scale)
            price.append(-value)
    assert len(b)==len(C) and C.shape[1]==len(price)
    # Cyclic and pentagonal components cannot overlap. Any repeated mark
    # or alternative decompositions are a relaxation of the target set.
    import scipy.optimize as so
    result=so.linprog(np.asarray(price,float)/scale,A_ub=C,b_ub=b,bounds=(0,1),method='highs')
    if not result.success:return base+Q(sum(min(p,0)for p in price),scale)
    lam=[max(0,round(float(z)*(-scale)))for z in result.ineqlin.marginals]
    # Only Python integers from this point. For x in [0,1], C x <= b,
    # price.x >= (price + lam.C).x - lam.b.
    c=[p+sum(t*int(x)for t,x in zip(lam,col,strict=True)) for p,col in zip(price,C.T,strict=True)]
    return base+Q(sum(min(x,0)for x in c)-sum(t*int(y)for t,y in zip(lam,b,strict=True)),scale)
