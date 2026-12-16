"""Symmetry, contact and Morse index verification. The local and bridge results are inputs."""
from pathlib import Path
import sys,math,itertools,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'bridge'))
from check import A,Mat,T,ctx,eye,pd,scale,raw,data
if not __debug__: raise RuntimeError('Assertions required')
ctx.prec=220
n=21; pairs=list(itertools.combinations(range(n),2))
P=data('reference.txt');Z=data('saddle.txt')
def expanded(X,r):
    return Mat(n,3,[x+A(0,r) for x in X.entries()])
def form(X):
    U,W,S,L,b,_=raw(X)
    J=eye(63)-T(U)*U
    return J*(2*S+T(L)*scale(L,[3*v**5 for v in b]))*J+T(U)*U+T(W)*W
def spectrum(X,name,r):
    if '--propose' in sys.argv:
        import numpy as np
        B=form(X)
        w,V=np.linalg.eigh(np.array([[float(e) for e in row] for row in B.tolist()]))
        print('proposal',w[:5])
        (here/(name+'.txt')).write_text('\n'.join(' '.join(str(int(round(v*10**9))) for v in row) for row in V.tolist())+'\n')
    V=Mat([list(map(int,r.split()))for r in (here/(name+'.txt')).read_text().splitlines()])/10**9
    assert V.ncols()==V.nrows()==63
    W=raw(expanded(X,r))[1]
    pd(W*T(W)-eye(3))
    H=form(expanded(X,r)); U=T(V)*H*V; G=T(V)*V
    a,b=('0.0172','0.0174') if name=='minimum' else ('-0.009','-0.008')
    lower=U-A(a)*G;upper=U-A(b)*G
    pd(lower)
    assert upper[0,0]<0
    pd(Mat([row[1:]for row in upper.tolist()[1:]]))
    if name=='saddle':
        pd(Mat([row[1:]for row in U.tolist()[1:]]))
        H=form(expanded(X,'1e-6'))
        v=Mat([[w[0]] for w in V.tolist()])
        assert (T(v)*H*v)[0,0]<0
    print(name,'smallest eigenvalue strictly between',a,'and',b,'with all others larger than',b)
def graph(G):
    return [{j for j in range(21) if i!=j and G[i,j]>A('.44')} for i in range(21)]
def maps(A0,B):
    # Backtracking through all partial isomorphisms. No hash identifications.
    key=lambda A,i: (len(A[i]),tuple(sorted(len(A[j]) for j in A[i])))
    pool=[{j for j in range(21) if key(A0,i)==key(B,j)}for i in range(21)]
    def walk(d,used):
        if len(d)==21:
            yield tuple(d[i]for i in range(21));return
        c,i=min(((pool[i]-used,i) for i in range(21) if i not in d),key=lambda p:(len(p[0]),-len(A0[p[1]]&d.keys())))
        for j in sorted(c):
            if all((t in A0[i])==(w in B[j]) for t,w in d.items()):
                yield from walk({**d,i:j},used|{j})
    yield from walk({},set())
def g6(row):
    assert len(row)==36 and row[0]==84 and all(63<=x<127 for x in row[1:])
    e=0;out=[set()for i in range(21)]
    for j in range(21):
        for i in range(j):
            if (row[1+e//6]-63)>>(5-e%6)&1:
                out[i].add(j);out[j].add(i)
            e+=1
    return out
def identify():
    X=expanded(P,'1e-43')
    G=X*T(X); R=graph(G)
    assert all(G[i,j]>A('.4405686564') if j in R[i] else G[i,j]<A('.3538786142') for i,j in pairs)
    assert sorted(map(len,R))==[4]+[5]*10+[6]*10
    # Certify the hull independently. Affine determinants of all other labels
    # have a common strict sign at each graph triangle.
    triangles=[(i,j,k) for i,j,k in itertools.combinations(range(n),3) if j in R[i] and k in R[i]&R[j]]
    assert len(triangles)==38
    rows=X.tolist()
    for tri in triangles:
        signs=[]
        for l in range(21):
            if l not in tri:
                signs.append(Mat([rows[v]+[1] for v in (*tri,l)]).det())
        assert all(w>0 for w in signs) or all(w<0 for w in signs)
    group=list(maps(R,R))
    assert len(group)==4
    dets=[]
    base=Mat(rows[:3]).det()
    for p in group:
        assert all(p[p[i]]==i for i in range(n))
        assert max(abs(G[p[i],p[j]]-G[i,j]) for i,j in pairs)<A('1e-38')
        det=Mat([rows[p[i]] for i in range(3)]).det()*base
        assert det>0 or det<0
        dets.append(1 if det>0 else -1)
    assert sorted(dets)==[-1,-1,1,1]
    assert all(p[17]==17 for p in group)
    orbit={min(tuple(sorted((p[i],p[j]))) for p in group) for i,j in pairs}
    assert len(orbit)==69
    print('Local minimum: 57 contacts, 38 strict hull triangles, symmetry C2v, 69 pair orbits')
    lines=(here.parent/'hinges'/'after.g6').read_bytes().splitlines()
    hit=[(i,p) for i,line in enumerate(lines) for p in maps(R,g6(line))]
    assert len(hit)==4 and len({i for i,p in hit})==1
    print('Candidate index in hinges/after.g6, zero-based',hit[0][0],'map from P',hit[0][1])
if __name__=='__main__':
    identify()
    spectrum(P,'minimum','1e-43')
    spectrum(Z,'saddle','1e-10')
