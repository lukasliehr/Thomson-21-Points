"""Two independent signed compensation tests, at both ends of a deficient spoke."""
if __package__:
    from .turn import *
else:
    from turn import *

# Each row contains an outer point, its link and the link of the center.
# In both cyclic links the distinguished spoke comes first.
fans=[
 (8,[14,18,15,6,20], [8,18,1,9,19,20]),
 (3,[12,5,2,13,11], [3,5,4,10,7,11]),
 (0,[15,4,5,1,18], [0,4,10,6,8,18]),
 (6,[15,8,17,10], [6,8,18,0,4,10]),
]
ceilings=[619000,648000,559000,624000]
# Coefficients in ten-thousandths, center first.
ratios=[(773,1120),(595,1178),(885,990),(658,1120)]
geometry=json.loads((tree/'core/corners.json').read_text())
common={tuple(sorted(f)) for f in geometry['common_faces']}
quads=[[tuple(x) for x in h] for h in geometry['choices']]

def cycle(x):return list(zip(x,x[1:]+x[:1]))
def choices(v,ring):
    assert set(ring)=={x for e in C if v in e for x in e if x!=v}
    assert len(set(ring))==len(ring)
    assert 4<=len(ring)<=6
    want={tuple(sorted((v,i,j))) for i,j in cycle(ring)}
    # Choose the diagonal opposite v in every quadrilateral at v.
    triangles=set(common)
    for a,b in quads:
        if v in b:a,b=b,a
        for w in a:triangles.add(tuple(sorted((*b,w))))
    assert {t for t in triangles if v in t}==want
    radial={pair(v,i) for i in ring[1:]}
    sides={pair(i,j) for i,j in cycle(ring)}
    assert not radial&sides
    return radial,sides

def enclose(v,ring,limit,ratio):
    P=[S[pair(v,i)] for i in ring]
    R=[S[pair(i,j)] for i,j in cycle(ring)]
    N=len(P)
    T=A(limit)/10**6
    rho=A(ratio)/10000
    assert P[0]>T>low
    def test(t):
        h=rho*(P[0]-t)
        u=[t]+[p+h for p in P[1:]]
        L=[A(1)]+[-rho]*(N-1)
        value=A(0);slope=A(0)
        for k,r in enumerate(R):
            j=(k+1)%N
            p,q,w=u[k],u[j],r-h
            assert p>0 and q>0 and p<1 and q<1 and w>0 and w<1
            x=p.min(q/w)
            y=q.min(p/w)
            d=det(x,y,w)
            if not d>0:return None
            value+=angle(x,y,w)
            slope+=((y-x*w)*L[k]/(1-x*x)+(x-y*w)*L[j]/(1-y*y)-rho)/d.sqrt()
        return value,slope
    stack=[(low,T)]
    margin=A(1)
    count=0
    while stack:
        a,b=stack.pop()
        assert b-a>A('1e-10'),(v,ring,ratio,b,test(b))
        row=test(a.union(b))
        m=(a+b)/2
        if row is not None:
            derivative=row[1]
            if derivative>0:bound=test(b)[0]
            elif derivative<0:bound=test(a)[0]
            else:bound=test(m)[0]+abs(derivative)*(b-a)/2
            gap=2*A.pi()-bound
            if gap>0:
                margin=margin.min(gap)
                count+=1
                continue
        stack.extend([(a,m),(m,b)])
    return count,margin

def verify():
    assert len(common)==28 and len(quads)==5 and {e for q in quads for e in q}==set(map(tuple,D["variable"]))
    output=[]
    for i,(u,left,right) in enumerate(fans):
        v=left[0]
        assert right[0]==u
        seen=set();count=0;gap=A(1)
        for g in G:
            e=pair(g[u],g[v])
            if e in seen:continue
            seen.add(e)
            sets=[]
            for point,r,ratio in ((v,right,ratios[i][0]),(u,left,ratios[i][1])):
                link=[g[j] for j in r]
                up,down=choices(g[point],link)
                assert e not in up|down
                n,m=enclose(g[point],link,ceilings[i],ratio)
                count+=n;gap=gap.min(m)
                sets.append(dict(center=g[point],ratio=ratio,greater=sorted(up),smaller=sorted(down)))
            for key in ('greater','smaller'):
                assert not set(sets[0][key])&set(sets[1][key])
            output.append(dict(edge=e,upper=ceilings[i],tests=sets))
        assert seen==groups[i]
        print('PASS',pair(u,v),'spokes',len(seen),'ratios',ratios[i],'intervals',count,'margin >',gap.lower().str(7))
    return dict(scale=10**6,ratio_scale=10000,spokes=output)
if __name__=='__main__':
    import sys
    text=json.dumps(verify(),separators=(',',':'))+'\n'
    path=here/'ends.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
