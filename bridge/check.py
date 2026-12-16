"""Rigorous sparse comparison for N=21. Run with Python 3 and python-flint."""
from pathlib import Path
from itertools import combinations
from flint import arb as A, arb_mat as Mat, ctx
import struct,lzma
if not __debug__: raise RuntimeError("Enable assertions")
base=Path(__file__).resolve().parent
n,m=21,63
pairs=list(combinations(range(n),2))
directions=[{(0,2):1,(1,5):-1},
            {(7,8):1,(7,19):1,(10,20):-1,(11,20):-1},
            {(6,11):1,(6,19):1,(8,16):-1,(10,16):-1}]
def T(a):return a.transpose()
def eye(k):
    z=Mat(k,k)
    for i in range(k): z[i,i]=1
    return z
def scale(a,v):
    return Mat([[w*x for x in row] for row,w in zip(a.tolist(),v,strict=True)])
def pd(B):
    """LDL with outward-rounded entries. The exact matrix is symmetric."""
    size=B.nrows()
    assert size==B.ncols()
    v=B.tolist()
    for i in range(size):
        diag=v[i][i]
        assert diag>0,('not verified PD',size,i,diag)
        for j in range(i+1,size):
            c=v[j][i]/diag
            for k in range(i+1,j+1): v[j][k]-=c*v[k][i]
def data(name):
    x=[[A(int(s)) for s in row.split()] for row in (base/name).read_text().splitlines()]
    assert len(x)==n and all(len(r)==3 for r in x)
    return Mat([[a/sum(b*b for b in r).sqrt() for a in r] for r in x])
def raw(X):
    U=Mat(n,m); W=Mat(3,m)
    for i,row in enumerate(X.tolist()):
        for j,w in enumerate(row):
            U[i,3*i+j]=w
            W[(j+1)%3,3*i+j]=row[(j+2)%3]
            W[(j+2)%3,3*i+j]=-row[(j+1)%3]
    a=X*T(X); b=[]
    g=Mat(m,1); L=Mat(len(pairs),m); stress=Mat(m,m)
    for index,(i,j) in enumerate(pairs):
        t=a[i,j]
        assert 2-2*t>A('.56')
        z=1/(2-2*t).sqrt()
        b.append(z)
        for col in range(3):
            for r,l in ((i,j),(j,i)):
                f=3*r+col
                g[f,0]+=z**3*(X[l,col]-t*X[r,col])
                L[index,f]=X[l,col]
                stress[f,f]-=z**3*t/2
                stress[f,3*l+col]+=z**3/2
    return U,W,stress,L,b,g
def representation(L,b,U,G,J,penL,filename):
    """Integer proposal E, corrected so its cubic is exactly the required one."""
    D=scale(L,[3*v**5 for v in b])+penL*2
    F=U*G*J
    C=[Mat(m,m) for t in range(m)]
    for p,(i,j) in enumerate(pairs):
        ids=[3*i+k for k in range(3)]+[3*j+k for k in range(3)]
        for t in range(m):
            h=D[p,t]/2
            for k in range(3):
                C[t][3*i+k,3*j+k]+=h
                C[t][3*j+k,3*i+k]+=h
        for t in ids:
            h=A('2.5')*b[p]**7*L[p,t]
            for i0 in ids:
                for j0 in ids:
                    C[t][i0,j0]+=h*L[p,i0]*L[p,j0]
    for t in range(m):
        for i in range(m):
            C[t][i,i]-=F[i//3,t]
    # The array need not have any symmetry. Symmetrize in the last two indices.
    vals=struct.unpack('<%di'%(m**3),lzma.decompress((base/filename).read_bytes()))
    E=[Mat(m,m,list(vals[t*m*m:(t+1)*m*m]))/(2**20) for t in range(m)]
    E=[(e+T(e))/2 for e in E]
    R=[(c-e).tolist() for c,e in zip(C,E)]
    return [E[t]+Mat([[(R[t][i][j]+R[i][j][t]+R[j][t][i])/3 for j in range(m)] for i in range(m)]) for t in range(m)]
def anchor(X,filename,lower,gap,charge,eps):
    ctx.prec=420
    U,W,stress,L,b,g=raw(X)
    assert sum(x*x for x in g.entries())<A(eps)**2
    ctx.prec=152
    pd(T(X)*X-eye(3)*A('6.99'));pd(W*T(W))
    I=eye(m); J=I-T(U)*U
    P=I-T(W)*(W*T(W)).inv()*W
    k=A(20); mu=A('.22'); sigma=A('6.2'); K=A('6.4')
    M=Mat([[q.get(pair,0) for pair in pairs] for q in directions])
    penL=T(M)*scale(M*L,[A('.55')/h for h in (2,4,4)])
    G=stress+T(L)*(scale(L,[A('1.5')*z**5 for z in b])+penL)
    B=J*G*J+T(U)*U*k+T(W)*W*10-I*mu
    pd(B);pd(U*G*T(U)+eye(n)*2)
    assert (k+2)/4<K and all(49*v**5/32<K for v in b)
    print(filename,"quadratic terms and quartic costs verified",flush=True)
    E=representation(L,b,U,G,J,penL,filename)
    # Project both contracted variables to the space Wd = 0.
    H=P*B.inv()*P
    S=Mat([(H*e*H).entries() for e in E])*T(Mat([e.entries() for e in E]))
    pd(I*(sigma*sigma)-P*S*P)
    print("Verified cubic contraction with sigma = 6.2",flush=True)
    r=A('.16'); d=A('.422'); inner=A(lower)
    assert sigma*r<1 and r*A(2).sqrt()<A('.56')/2
    assert 3*d*d/A('6.99')<1 and d*d<r*r*(A('6.99')-r*r/2)
    for y in (r,inner):
        margin=A(gap)+y*y*(mu-K*y*y)-A('.55')*A(charge)-A(eps)*r
        print("Endpoint margin",margin.str(12))
        assert margin>0
    print("PASS: E <= E(P), Gram distance <= .422, three-direction sum <=",charge,"imply displacement <",lower)
def norm2(M):return sum(x*x for x in M.entries())
def features(X):
    G=X*T(X)
    return [sum(h*G[i,j] for (i,j),h in q.items()) for q in directions]
def main():
    ctx.prec=420
    X=data('reference.txt')
    Z=data('saddle.txt')
    _,_,_,_,b,g=raw(X)
    assert sum(x*x for x in g.entries())<A('1e-210')
    _,_,_,_,bz,_=raw(Z)
    assert A('.00000627')<sum(bz)-sum(b)<A('.00000628')
    print("Reference gradient < 1e-105. Central anchor energy excess", (sum(bz)-sum(b)).str(12),flush=True)
    ctx.prec=152
    p=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
    assert [p[i] for i in p]==list(range(n))
    # Swapping the labelling maps the uncentered features (A,B,C) to (-A,-C,-B).
    for q,r in zip(directions,[directions[0],directions[2],directions[1]]):
        assert {tuple(sorted((p[i],p[j]))):-v for (i,j),v in q.items()}==r
    v=Mat([[238225474067,788220207452,567413013659]])
    H=eye(3)-T(v)*v*2/norm2(v)
    Y=Mat([X.tolist()[i] for i in p])*H
    for A0 in (X,Y):
        assert norm2(A0-Z)<A('.05357')**2
        assert norm2(A0*T(A0)-Z*T(Z))<2*A('.14175')**2
    assert norm2((X+Y)/2-Z)<A('.00251')**2
    h=A('.056')
    assert h*h+A('.05357')**2+2*h*A('.00251')<A('.0795')**2
    a,b,c=features(X)
    assert A('.08668')<-a<A('.08670') and abs(b)+abs(c)<A('1e-10')
    assert all(abs(t)<A('1e-10') for t in features(Z))
    d=A('.0022').sqrt()+A('1e-9')
    assert (A('.034')+A('1e-9'))**2/2+d*d/4<A('.00113')
    assert max(A('.14')-A('.08668'),A('.08670')-A('.034'))**2/2+d*d/4<A('.002')
    print("Permutation and near-center coverage verified",flush=True)
    anchor(X,'proposal.xz','.079','0','.002','1e-105')
    anchor(Z,'central.xz','.056','.00000627','.00113','1e-11')
    print("PASS: two-anchor slab, displacement < .0795 to some relabelling of P")
    # A wider three-direction criterion for the displacement-.10199 result.
    h=A(".084")
    assert h*h+A(".05357")**2+2*h*A(".00251")<A(".1019")**2
    d=A(".0056").sqrt()+A("1e-9")
    assert (A(".040")+A("1e-9"))**2/2+d*d/4<A(".00221")
    assert max(A(".135")-A(".08668"),A(".08670")-A(".040"))**2/2+d*d/4<A(".00260")
    for y0,charge in [(".1018",".00260"),(".084",".00221")]:
        for y in (A(y0),A(".16")):
            assert y*y*(A(".22")-A("6.4")*y*y)-A(".55")*A(charge)-A("1e-11")*A(".16")>A("4e-7")
    print("PASS: wider slab, displacement < .1019 to some relabelling of P")
    assert A(".0008")*((A(".08668")-A(".040"))/2-A("1e-99"))**2-A("1e-200")>A("4e-7")
    print("Center slab margin > 4e-7 when combined with the separate local theorem")
if __name__=='__main__':main()
