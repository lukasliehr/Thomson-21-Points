"""Verify compressed D8 or D10 witnesses against the invariant two-event envelope."""
from fractions import Fraction as Q
import sys
if __package__:
    from .turn import *
else:
    from turn import *
sys.path.insert(0,str(tree))
from stability.verify import Z,P,ball,codec,check16

def check(name,floors,coefficient,goal):
    assert [len(g) for g in groups]==[8,8,4,4]
    cut={e:x for g,x in zip(groups,floors,strict=True) for e in g}
    assert D['scale']==10**6 and len(D['envelope'])==len(pairs)==210
    ct=codec.unpack(here/(name+'.xz'))
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    c,centers=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c==Q(coefficient)
    for p in G:
        assert sorted(p)==list(range(21))
        assert {pair(p[i],p[j]):l for (i,j),l in cut.items()}==cut
        assert [D['envelope'][pairs.index(pair(p[i],p[j]))] for i,j in pairs]==D['envelope']
    for e,(l,h) in zip(pairs,D['envelope'],strict=True):
        assert abs(Z[e]-ball(centers[e]))<A('1e-9')
        a,b=[check16.as_fraction(ct.pair[e][key]) for key in ('lo','hi')]
        v=max(l,cut.get(e,-10**6))
        assert a<=Q(v,10**6)<Q(h,10**6)<=b,(e,a,b,v,h)
        assert P[e]>A(v)/10**6 and P[e]<A(h)/10**6
    print('PASS. Invariant envelope, all 210 intervals, floors',floors,flush=True)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    lower=check16.dec_floor(B,18)
    print(name,'strict lower',lower,'coefficient',c,flush=True)
    assert Q(lower)<B
    assert Q('167.6416224')-B<c*(Q(goal)-Q('0.00000002'))**2
    assert Q(goal)<=Q('.6462')
    print('PASS. Gram distance <',goal,'and hence entry.')
    return cut

def stronger():
    floors=[611000,643000,550000,580000]
    cut=check('band8',floors,'.0075','.543')
    fail=[[i,j,cut[i,j]] for i,j in sorted(set(groups[2])|set(groups[3]))]
    assert len(fail)==8
    for event in D['events']:
        e=tuple(event['edge'])
        assert e in groups[0] or e in groups[1]
        assert {tuple(row[:2]) for row in event['near_any_below']}==set(groups[2])|set(groups[3])
        remaining=set(groups[0])|set(groups[1])
        remaining.remove(e)
        for i,j,a,b,c in event['inequalities']:
            remaining.remove((i,j))
            assert a>0 and b>0 and c+b*cut[e]==a*cut[i,j]
        assert not remaining
    thresholds={}
    for name,T,prices,threshold in [('Z',S,Zprices,91000),('P',SP,Pprices,61800)]:
        def cost(i,l):
            return 2*A(prices[-1][-1][2][i])*(min(T[e].lower() for e in groups[i])-A(l))
        x=min(cost(0,'.619'),cost(1,'.648'))
        y=min(cost(2,'.550'),cost(3,'.580'))
        assert x+y>A(threshold)/10**6
        if name=='Z':
            assert y>A('.07110')
            for i,edge_limit,r,s in [(2,'.550','.0885','.0990'),(3,'.580','.0658','.1120')]:
                deficit=min(T[e].lower() for e in groups[i])-A(edge_limit)
                assert A(r)*deficit>A('.00441') and A(s)*deficit>A('.00566')
            print('PASS. One center exceeds .07110, with two distinct signed changes above .00441 and .00566.')
        thresholds[name]=threshold
        print('PASS.',name,'near-band signed total above',threshold,'millionths.')
    result=dict(scale=10**6,entry=[[i,j,cut[i,j]] for i,j in sorted(cut)],
                near_any_below=fail,near_signed_total=thresholds,
                near_one_center_Z=71100,near_distinct_changes_Z=[4410,5660])
    path=here/'band.json'
    text=json.dumps(result,separators=(',',':'))+'\n'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
if __name__=='__main__':stronger()
