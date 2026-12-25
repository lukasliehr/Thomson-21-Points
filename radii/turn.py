"""Simultaneous signed bounds from all six sectors at every center."""
from pathlib import Path
import itertools,json
from flint import arb as A,ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=144
here=Path(__file__).resolve().parent
tree=here.parent
pair=lambda i,j:tuple(sorted((i,j)))
D=json.loads((tree/'core/exterior.json').read_text())
pairs=list(itertools.combinations(range(21),2))
C=set(map(tuple,D['contacts']))
G=D['permutations']
def orbit(e):return {pair(g[e[0]],g[e[1]]) for g in G}
groups=[orbit(e) for e in [(8,14),(3,12),(0,15),(6,15)]]
group={e:i for i,g in enumerate(groups) for e in g}
assert len(group)==24 and list(map(len,groups))==[8,8,4,4]
old=json.loads((tree/'joint/chart.json').read_text())
faces={tuple(sorted(f)) for f in old['faces']}
def stars():
    v=14
    ring=[8,18,1,9,19,20]
    links={}
    for g in G:
        k=g[v];z=[g[j] for j in ring]
        adj={q for e in C if k in e for q in e if q!=k}
        assert set(z)==adj and len(adj)==6
        sides=[pair(i,j) for i,j in zip(z,z[1:]+z[:1])]
        assert all(e in C and tuple(sorted([*e,k])) in faces for e in sides)
        links[k]=z
    assert set(links)=={12,13,14,15}
    assert all(not set(e)&set(links) for e in D["variable"])
    rims=[]
    for k,z in links.items():
        spokes=[pair(i,k) for i in z]
        assert sorted(group[e] for e in spokes)==[0,0,1,1,2,3]
        rims.extend(pair(i,j) for i,j in zip(z,z[1:]+z[:1]))
    assert len(rims)==24 and not set(rims)&set(group)
    return links
rings=stars()
def gram(source):
    X=[list(map(int,l.split())) for l in (tree/source).read_text().splitlines()]
    assert len(X)==21 and all(len(r)==3 for r in X)
    dot=lambda i,j:sum(x*y for x,y in zip(X[i],X[j]))
    return X,{e:A(dot(*e))/A(dot(e[0],e[0])*dot(e[1],e[1])).sqrt() for e in pairs}
X,S=gram('bridge/saddle.txt')
XP,SP=gram('local/reference.txt')
low,cap,rim=map(A,('.44','.7915','.501'))
def angle(p,q,r):
    return ((r-p*q)/((1-p*p)*(1-q*q)).sqrt()).acos()
def det(p,q,r):
    return 1+2*p*q*r-p*p-q*q-r*r
def triple(X,i,j,k):
    return sum(X[i][u]*(X[j][(u+1)%3]*X[k][(u+2)%3]-X[j][(u+2)%3]*X[k][(u+1)%3]) for u in range(3))

def support(P,Q,R,a,b,p0,q0,high):
    # Prove a piecewise linear majorant for the sector when the side equals R.
    start=angle(P,Q,R)
    total=0
    for dx,u in [(p0-P,a),(cap-P,high)]:
        for dy,v in [(q0-Q,b),(cap-Q,high)]:
            stack=[(A(0),A(1),A(0),A(1),0)]
            while stack:
                x,y,l,h,n=stack.pop()
                assert n<32,(P,Q,a,b,x,y,l,h)
                # Parameters increase outwards from the anchor.
                p=P+dx*x.union(y);q=Q+dy*l.union(h)
                d=det(p,q,R)
                if d>0:
                    g=d.sqrt()
                    dp=dx*((q-p*R)/((1-p*p)*g)-u)
                    dq=dy*((p-q*R)/((1-q*q)*g)-v)
                    # Replace a monotone variable by the maximizing endpoint.
                    if dp>0:x=y
                    if dp<0:y=x
                    if dq>0:l=h
                    if dq<0:h=l
                    if x==0 and y==0 and h==0 and l==0:
                        total+=1;continue
                    p1=P+dx*((x+y)/2); q1=Q+dy*((l+h)/2)
                    value=angle(p1,q1,R)-start-u*(p1-P)-v*(q1-Q)
                    if value+abs(dp)*(y-x)/2+abs(dq)*(h-l)/2<0:
                        total+=1;continue
                    assert value<0,(float(P),float(Q),float(a),float(b),float(p1),float(q1),float(value))
                if y-x>h-l:
                    m=(x+y)/2
                    stack.extend([(x,m,l,h,n+1),(m,y,l,h,n+1)])
                else:
                    m=(l+h)/2
                    stack.extend([(x,y,l,m,n+1),(x,y,m,h,n+1)])
    return total

def run(X,S,gain,down,rise,modes):
    assert D['scale']==10**6
    assert all(440000<=a<b<=791500 for e,(a,b) in zip(pairs,D['envelope'],strict=True) if e in C)
    assert min(min(det(x,y,z).lower() for x,y in itertools.product((low,cap),repeat=2)) for z in (rim,cap))>0
    # (floors on B,A, decreasing-spoke prices on B,A,D1,D2)
    for k,ring in sorted(rings.items()):
        ts=[]
        total=[0]*len(modes)
        for i,j in zip(ring,ring[1:]+ring[:1]):
            e,f,r=pair(i,k),pair(j,k),pair(i,j)
            ts.append(triple(X,k,i,j))
            P,Q,R=S[e],S[f],S[r]
            assert D['envelope'][pairs.index(r)][0]>=501000
            assert R>P*Q and A('.69')<R<A('.72')
            assert low<P<cap and low<Q<cap
            assert 1/det(low,low,R).sqrt()>A(rise)
            assert low+cap>2*cap*R
            assert 1/det(cap,cap,R).sqrt()<A(down)
            assert angle(cap,cap,rim)-angle(cap,cap,R)<A(down)*(R-rim)
            for m,(fb,fa,w) in enumerate(modes):
                assert set((group[e],group[f])) in ({0,1},{1,2},{0,3})
                p0,q0=[A((fb,fa,'.44','.44')[group[t]]) for t in (e,f)]
                a,b=[A(w[group[t]]) for t in (e,f)]
                assert p0<P and q0<Q
                total[m]+=support(P,Q,R,a,b,p0,q0,A(gain))
        assert max(ts)<0 or min(ts)>0
        print('PASS center',k,'six sectors, terminal rectangles',total)
Zprices=('1.08','2.76','1.58',[
    ('.44','.44',('.40','.40','.40','.40')),
    ('.599','.632',('.58','.49','.64','.50')),
    ('.611','.643',('.60','.485','.675','.53'))])
Pprices=('1.11','2.78','1.56',[
    ('.44','.44',('.38','.38','.38','.38')),
    ('.599','.632',('.55','.41','.62','.50')),
    ('.611','.643',('.55','.41','.62','.51'))])
if __name__=='__main__':
    print('Exchange table')
    run(X,S,*Zprices)
    print('Trial table')
    run(XP,SP,*Pprices)
