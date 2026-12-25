"""Conservative interval tests. Inputs are in the main labels, in millionths."""
if __package__:
    from .turn import *
    from .score import upper,sides
else:
    from turn import *
    from score import upper,sides

from fractions import Fraction
ends=json.loads((here/'ends.json').read_text())
band=json.loads((here/'band.json').read_text())
thin=json.loads((here/'thin.json').read_text())
totals=json.loads((here/'score.json').read_text())
def reasons(box):
    """Return sufficient reasons a box misses the noncongruent exterior.

    The hypothesis is a global minimizer in the checked main labels.
    All endpoints are treated as closed. An empty list is inconclusive.
    """
    if len(box)!=210 or any(not(type(l) is type(h) is int and -10**6<=l<=h<=10**6) for l,h in box):
        raise ValueError('Use 210 ordered interval endpoints in millionths')
    if not all(l<=a and b<=h for (l,h),(a,b) in zip(D['envelope'],box,strict=True)):
        raise ValueError('First intersect with the core/exterior.json envelope')
    vals=dict(zip(pairs,box,strict=True))
    lo={e:A(l)/10**6 for e,(l,h) in vals.items()}
    hi={e:A(h)/10**6 for e,(l,h) in vals.items()}
    def floors(v,w):
        return all(vals[e][0]>=m for g,m in zip(groups[:2],(v,w),strict=True) for e in g)
    near=floors(611000,643000)
    out=[]
    if floors(619000,648000):out.append('16-spoke entry')
    if near and not any(vals[i,j][0]<v for i,j,v in band['near_any_below']):
        out.append('24-spoke entry')
    if near and not any(vals[i,j][0]<v for i,j,v in thin['near_any_below']):
        out.append('20-spoke entry')
    middle=near and all(vals[e][0]>=550000 for e in groups[2])
    for name in ('Z','P'):
        cut=(thin['near_signed_total'][name] if near else totals[name]['threshold'])
        if middle:cut=thin['near_middle_signed_total'][name]
        if upper(box,name)<=cut*10**8:out.append(name+' signed entry')
    for name,T,prices in [('Z',S,Zprices),('P',SP,Pprices)]:
        u,d,c,modes=prices
        allsmall=True
        for k,r in rings.items():
            spokes=[pair(k,i) for i in r]
            h=sum((hi[e]-T[e]).max(A(0)) for e in spokes)*2*A(u)
            for e in sides(r):
                x=T[e]-lo[e]
                h+=(A(d)*x).max(A(c)*x)
            if not h<A('.07110'):allsmall=False
            for fb,fa,loss in modes:
                if not all(group[e]>=2 or vals[e][0]>=Fraction((fb,fa)[group[e]])*10**6 for e in spokes):
                    continue
                need=sum(2*A(loss[group[e]])*(T[e]-hi[e]).max(A(0)) for e in spokes)
                if h<need:
                    out.append(f'{name} six sectors at {k}')
                    break
        if name=='Z' and near and allsmall:out.append('Z four centers')
    for row in ends['spokes']:
        e=tuple(row['edge'])
        if vals[e][1]>row['upper']:continue
        for test in row['tests']:
            q=(S[e]-hi[e])*test['ratio']/ends['ratio_scale']
            if all(hi[i,j]<S[i,j]+q for i,j in test['greater']) and all(lo[i,j]>S[i,j]-q for i,j in test['smaller']):
                out.append(f"spoke {e} at endpoint {test['center']}")
    return out

if __name__=='__main__':
    assert not reasons(D['envelope'])
    for row in D['events']:assert not reasons(row['intervals'])
    for ref,tag in [(S,'Z'),(SP,'P')]:
        box=[]
        for e in pairs:
            k=int((ref[e]*10**6).lower().floor().unique_fmpz())
            box.append([k,k+1])
        why=reasons(box)
        assert tag+' signed entry' in why and '24-spoke entry' in why and '20-spoke entry' in why
        assert not any('six sectors' in s or 'endpoint' in s for s in why)
    for row in ends['spokes']:
        box=[]
        for e in pairs:
            k=int((S[e]*10**6).lower().floor().unique_fmpz())
            box.append([k,k+1])
        v=row['upper']
        box[pairs.index(tuple(row['edge']))]=[v-1,v]
        why=reasons(box)
        assert sum('endpoint' in s for s in why)==2
    print('PASS. Two reference controls, wide envelope and branches, 24 one-edge controls.')
