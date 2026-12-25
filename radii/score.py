"""Entry from a signed sum of the four six-spoke tests."""
if __package__:
    from .turn import *
else:
    from turn import *
from collections import Counter
from fractions import Fraction as F

def sides(link):
    return [pair(i,j) for i,j in zip(link,link[1:]+link[:1])]

def verify(name,S,prices,limit,near):
    rise,down,up,modes=prices
    weights=Counter(e for link in rings.values() for e in sides(link))
    assert len(weights)==20 and Counter(weights.values())=={1:16,2:4}
    margins=[min(S[e].lower() for e in g) for g in groups]
    assert [v[:2] for v in modes]==[('.44','.44'),('.599','.632'),('.611','.643')]
    def cost(m,i,s):
        return 2*A(modes[m][2][i])*(margins[i]-A(s))
    severe=min(cost(0,0,'.599'),cost(0,1,'.632'))
    middle=min(cost(1,0,'.611'),cost(1,1,'.643'))
    trigger=min(cost(2,0,'.619'),cost(2,1,'.648'))
    other=min(cost(2,2,'.559'),cost(2,3,'.624'))
    assert min(severe,middle)>A(limit)/10**6
    assert trigger+other>A(near)/10**6>A(limit)/10**6
    print('PASS.',name,'signed total above',limit,'millionths on the exterior and',near,'millionths in the near bands.')
    # The upper endpoint for H uses an outward choice of reference rounding.
    coeff=[]
    for e in sorted(set(group)|set(weights)):
        z=int((S[e]*10**12).lower().floor().unique_fmpz())
        assert z<S[e]*10**12<z+1
        if e in group:
            h,l=200*F(rise),F(0)
        else:
            h,l=-100*F(up)*weights[e],100*F(down)*weights[e]
        assert h.denominator==l.denominator==1 and h+l>=0
        coeff.append([*e,z+(e in weights),int(h),int(l)])
    return dict(center_scale=10**12,price_scale=100,threshold=limit,near_threshold=near,
                threshold_scale=10**6,terms=coeff)

def upper(box,name='Z'):
    """Integer upper bound on the signed total, in units of 10^-14."""
    if len(box)!=210 or any(not(type(l) is type(h) is int and -10**6<=l<=h<=10**6) for l,h in box):
        raise ValueError('Use 210 ordered interval endpoints in millionths')
    source=json.loads((here/'score.json').read_text())[name]
    out=0
    for i,j,z,h,l in source['terms']:
        a,b=box[pairs.index((i,j))]
        out+=max(h*((b if h>=0 else a)*10**6-z),l*(z-a*10**6))
    return out

if __name__=='__main__':
    import sys
    d={'Z':verify('Z',S,Zprices,28750,44620),'P':verify('P',SP,Pprices,17200,37000)}
    text=json.dumps(d,separators=(',',':'))+'\n'
    path=here/'score.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
    for name,G in [('Z',S),('P',SP)]:
        box=[]
        for e in pairs:
            k=int((G[e]*10**6).lower().floor().unique_fmpz())
            assert k<G[e]*10**6<k+1
            box.append((k,k+1))
        assert upper(box,name)<d[name]['threshold']*10**8
        assert upper(D['envelope'],name)>d[name]['near_threshold']*10**8
    print('PASS. Each signed sum has 44 terms including four shared rims counted twice.')
