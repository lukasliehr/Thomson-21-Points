"""Entry from 52 or 57 product intervals and the global cap .792."""
from algebra import *
from itertools import product
base=root.parent
def load(path):return json.loads((base/path).read_text())
front=load('advance/final/frontier.json')
layout=load('continuum/labels.json')
labels=front['reference_to_record']
assert sorted(labels)==list(range(n)) and front['candidate']==8
assert set(layout)==set(map(str,(2,3,4,5,7,8,12,20,21)))
P=normalize(read(base/'local/reference.txt'))
W=X*(T(X)*X).inv()*T(X)
mu=A('3.878')
rho=A('1.15')
floor=A('.0004')
def determinant(x,y,z):
    return 1+2*x*y*z-x*x-y*y-z*z
def deriv(x,y,z):
    return (y+z-x-1)/((1+x)*determinant(x,y,z).sqrt())
def area(t):
    return 2*(determinant(*t).sqrt()/(1+sum(t))).atan()
def cost(v,width,r):
    # Upper bound on the second directional derivative of minus the area
    # minus the convexity residual on each edge (half paid by each face).
    box=[x+A(0,w*r) for x,w in zip(v,width)]
    D=determinant(*v)
    delta=sum(width[i]*r*2*abs(box[i]-box[i-1]*box[i-2]) for i in range(3))
    a=D+A(0,delta)
    assert a>0
    h=a.sqrt()**3
    d=A(0)
    off=[]
    for i,x in enumerate(box):
        y,z=box[(i+1)%3],box[(i+2)%3]
        q=y+z-x-1
        Hxx=-(y+z)/((1+x)**2*a.sqrt())+q*(x-y*z)/((1+x)*h)
        Hxy=(1-z)*(1+z-x-y)/h
        val=-mu*Hxx-A('1.5')/(2-2*x).sqrt()**5
        d+=width[i]**2*max(A(0),val.upper())
        off.append(-2*mu*Hxy*width[i]*width[(i+1)%3])
    # After replacing negative diagonal entries by zero a maximum occurs
    # at a corner. The three off-diagonal signs have product one.
    w=max(sum(s*x for x,s in zip(off,sign)).upper() for sign in product((-1,1), repeat=3) if sign[0]*sign[1]*sign[2]==1)
    return d+w
def bound(v,width):
    N=12
    return sum(cost(v,width,A(i)/N)*(2*(N-i)+1) for i in range(1,N+1))/(2*N**2)

def check(rad):
    idx=8
    edges=set(map(tuple,front['cases'][int(idx)]['edges']))
    assert len(edges)==57
    faces=front['cases'][int(idx)]['faces']
    counts=[tuple(sorted(e)) for f in faces for e in combinations(f,2)]
    assert len(counts)==114 and set(counts)==edges and all(counts.count(e)==2 for e in edges)
    # All rows are in reference order.
    G=P*T(P)
    inv=[labels.index(i) for i in range(n)]
    S=Mat(n,n)
    def add(i,j,x):
        S[i,j]+=x/2
        S[j,i]+=x/2
        S[i,i]-=x*G[i,j]/2
        S[j,j]-=x*G[i,j]/2
    en=A(0)
    for i,j in pairs:
        f=1/(2-2*G[i,j]).sqrt()
        en+=f
        add(i,j,f**3)
    areas=A(0); budget=A(0)
    for f in faces:
        i,j,k=(inv[u] for u in f)
        e=[(i,j),(j,k),(k,i)]
        v=[G[u,w] for u,w in e]
        assert determinant(*v)>0 and min(v)>0
        areas+=area(v)
        for h,(r,t) in enumerate(e):add(r,t,mu*deriv(*v[h:],*v[:h]))
        budget+=bound(v,[A(rad[tuple(sorted((f[h],f[(h+1)%3])))])/10**6 for h in range(3)])
    assert abs(areas-4*A.pi())<A('1e-20')
    pd(S-rho*(eye(n)-W)+floor*eye(n))
    excess=en-A('167.6416224')+rho*A('.03629')-21*floor-budget-mu*A('1e-20')
    print('Area excess',float(excess.mid()),'largest width',max(rad.values()),flush=True)
    assert excess>A('.001')
def cap_test(rad):
    # Opposite sides and winding follow from the box and the global cap.
    idx=8
    assert layout['8']==list(range(n))
    faces=front['cases'][idx]['faces']
    edges=front['cases'][idx]['edges']
    inv=[labels.index(i) for i in range(n)]
    G=P*T(P)
    def val(i,j):return G[inv[i],inv[j]]+A(0,A(rad[tuple(sorted((i,j)))])/10**6)
    def detbox(a,b,c):
        mid=lambda x:x.mid()
        v=list(map(mid,(a,b,c)))
        Q=(a,b,c)
        return determinant(*v)+A(0,sum(2*abs(Q[i]-Q[i-1]*Q[i-2])*Q[i].rad() for i in range(3)))
    def hi(i,j,x,y):
        a,b,c,d,e=val(i,j),val(i,x),val(j,x),val(i,y),val(j,y)
        D,F=detbox(a,b,c),detbox(a,d,e)
        assert D>0 and F>0
        return (b+c)*(d+e)/(2*(1+a))+(b-c)*(d-e)/(2*(1-a))+(D*F).sqrt()/(1-a*a)
    def infer(i,j,k):
        # The link of k is a five-cycle. Traverse the four known sectors.
        faces_k=[f for f in faces if k in f and set(f)!={i,j,k}]
        assert len(faces_k)==4
        adj={}
        for f in faces_k:
            a,b=[t for t in f if t!=k]
            adj.setdefault(a,[]).append(b)
            adj.setdefault(b,[]).append(a)
        seq=[i]
        while seq[-1]!=j:
            t,=[h for h in adj[seq[-1]] if h not in seq]
            seq.append(t)
        assert len(seq)==5 and len(set(seq))==5
        angle=0
        derivatives={}
        def add(i,j,x):
            e=tuple(sorted((i,j)))
            derivatives[e]=derivatives.get(e,A(0))+x
        for x,y in zip(seq,seq[1:]):
            a,b,c=val(k,x),val(k,y),val(x,y)
            D=detbox(a,b,c)
            assert D>0
            add(k,x,(b-c*a)/((1-a*a)*D.sqrt()))
            add(k,y,(a-c*b)/((1-b*b)*D.sqrt()))
            add(x,y,-1/D.sqrt())
            angle+=((c-a*b)/((1-a*a)*(1-b*b)).sqrt()).acos()
        for h in range(1,4):
            assert hi(k,seq[h],seq[h-1],seq[h+1])>A('.792')
        a,b=val(k,i),val(k,j)
        H=((1-a*a)*(1-b*b)).sqrt()
        for e in derivatives:derivatives[e]*=-H*angle.sin()
        add(k,i,b-a*H*angle.cos()/(1-a*a))
        add(k,j,a-b*H*angle.cos()/(1-b*b))
        delta=sum(abs(d)*rad[e] for e,d in derivatives.items())
        # The same expression at the center equals its stored product.
        def center(u,v):return G[inv[u],inv[v]]
        ac=0
        for x,y in zip(seq,seq[1:]):
            a,b,c=center(k,x),center(k,y),center(x,y)
            ac+=((c-a*b)/((1-a*a)*(1-b*b)).sqrt()).acos()
        a,b=center(k,i),center(k,j)
        q=a*b+((1-a*a)*(1-b*b)).sqrt()*ac.cos()
        r=int((abs(q-G[inv[i],inv[j]])*10**6+delta).upper().ceil().unique_fmpz())+1
        rad[tuple(sorted((i,j)))]=r
    if len(rad)==52:
        for i,j,k in [(0,4,5),(2,7,8),(4,10,11),(6,7,14),(9,17,16)]:
            infer(i,j,k)
        print('Reconstructed bounds',list(rad.values())[-5:])
    assert set(rad)==set(map(tuple,edges))
    for i,j in edges:
        assert 0<val(i,j)<1
        x,y=[u for f in faces if i in f and j in f for u in f if u!=i and u!=j]
        assert hi(i,j,x,y)>A('.792'),(i,j,hi(i,j,x,y))
    total=A(0)
    for i,j,k in faces:
        a,b,c=val(i,j),val(j,k),val(k,i)
        total+=2*(detbox(a,b,c).sqrt()/(1+a+b+c)).atan()
    assert total<6*A.pi()
    for i in range(n):
        arcs=[set(f)-{i} for f in faces if i in f]
        neighbors={j for e in edges if i in e for j in e if i!=j}
        assert len(arcs)==len(neighbors)>=3
        assert all(sum(j in a for a in arcs)==2 for j in neighbors)
        visited={min(neighbors)}
        for _ in range(len(arcs)):
            visited.update(set().union(*(a for a in arcs if a&visited)))
        assert visited==neighbors
shared=set.intersection(*[{tuple(sorted((perm.index(a),perm.index(b)))) for a,b in front['cases'][int(j)]['edges']} for j,perm in layout.items()])
assert len(shared)==52
for support,rad in [(set(map(tuple,front['cases'][8]['edges'])),10000),(shared,3800)]:
    print(len(support),'input products, half-width in millionths',rad)
    widths={e:rad for e in support}
    cap_test(widths)
    check(widths)
print('PASS. Under the energy ceiling and product cap, each box implies D_Z < .03629.')
