"""Simultaneous angular costs of one, two or three deficient spokes."""
if __package__:
    from .audit import *
else:
    from audit import *
from radii.turn import S,SP,rings,pair,angle,det
from radii.turn import groups as old_groups
assert list(map(set,groups))==old_groups

def cost(table,cuts):
    """Lower bounds on the four individual signed sums.

    cuts maps some spokes to integer upper bounds, in millionths.
    """
    result={}
    for k,ring in rings.items():
        total=A(0)
        for i,j in zip(ring,ring[1:]+ring[:1]):
            e,f,w=pair(i,k),pair(j,k),pair(i,j)
            p,q,r=(table[t] for t in (e,f,w))
            assert p>q*r and q>p*r
            if e not in cuts and f not in cuts:continue
            u=A(cuts[e])/10**6 if e in cuts else p
            v=A(cuts[f])/10**6 if f in cuts else q
            if e in cuts:assert u<p
            if f in cuts:assert v<q
            x=u.min(v/r)
            y=v.min(u/r)
            assert x>0 and y>0 and det(x,y,r)>0
            z=angle(p,q,r)-angle(x,y,r)
            assert z>0
            total+=z
        result[k]=total
    return result

def alternatives():
    B,A0,D1,D2=groups
    def fail(b,a):return [{f:b} for f in B]+[{f:a} for f in A0]
    return [
      fail(609000,641000),
      [r|{e:559000} for r in fail(611000,643000) for e in D1],
      [r|{e:550000} for r in fail(613000,644000) for e in D1],
      [r|{e:559000,f:580000} for r in fail(613000,644000) for e in D1 for f in D2],
    ]

def thresholds(rows,k):
    return [min(r[i] for r in rows[k:]) for i in [0,1]]

def signed():
    out={}
    assert list(map(len,alternatives()))==[16,64,64,256]
    for name,T in [('Z',S),('P',SP)]:
        def floor(x):
            z=int((x.lower()*10**6).floor().unique_fmpz())
            assert x>A(z)/10**6
            return z
        rows=[]
        for cases in alternatives():
            charges=[list(cost(T,r).values()) for r in cases]
            total=min(floor(sum(z)) for z in charges)
            peak=min(max(floor(x) for x in z if x>0) for z in charges)
            rows.append([total,peak])
        out[name]=rows
        print(name,'signed bounds by case',rows)
        print(name,'cumulative minimum',[thresholds(rows,k) for k in range(4)])
    regions=['all','extended','near','near_and_all_D1_at_least_550000']
    use={r:{k:thresholds(v,n) for k,v in out.items()} for n,r in enumerate(regions)}
    for k,cases in enumerate(alternatives()):
        need=use[regions[k]]
        for r in cases:
            a,b=cost(S,r),cost(SP,r)
            assert any(a[j]>A(need['Z'][1])/10**6 and b[j]>A(need['P'][1])/10**6 for j in rings)
    print('PASS. One common center exceeds both displayed peak thresholds.')
    return dict(scale=10**6,values=out,total_and_peak=use)
if __name__=='__main__':
    text=json.dumps(signed(),separators=(',',':'))+'\n'
    path=here/'signed.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
