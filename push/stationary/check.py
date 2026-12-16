"""An enlarged local theorem by a joint certificate on three soft variables
and 57 transverse variables. Run with python-flint 0.8.0, assertions enabled.
"""
from pathlib import Path
import sys,lzma
from math import comb
root=Path(__file__).resolve().parent
from itertools import combinations
from math import factorial
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=420
base=root.parent.parent/'local'
n,m,p,s=21,63,210,57
pairs=list(combinations(range(n),2))
def T(a): return a.transpose()
def eye(k):
    z=Mat(k,k)
    for i in range(k): z[i,i]=1
    return z
def diag(d):
    z=Mat(len(d),len(d))
    for i,x in enumerate(d): z[i,i]=x
    return z
def scale(a,v):
    assert a.nrows()==len(v)
    return Mat([[w*x for x in row] for row,w in zip(a.tolist(),v)])
def hcat(*args):
    return Mat([sum(row,[]) for row in zip(*(a.tolist() for a in args))])
def cols(a,start,end):
    return Mat([row[start:end] for row in a.tolist()])
def pd(B):
    # Symmetric interval LDL using the lower triangle.
    n=B.nrows()
    assert n==B.ncols()
    v=B.tolist()
    for i in range(n):
        diag=v[i][i]
        assert diag>0,('not verified PD',n,i,diag)
        for j in range(i+1,n):
            c=v[j][i]/diag
            for k in range(i+1,j+1): v[j][k]-=c*v[k][i]
def cap(M,t):
    # Strict upper bound on the matrix 2-norm.
    if M.nrows()>M.ncols(): M=T(M)
    pd(eye(M.nrows())*(A(t)**2)-M*T(M))
def small(M,t):
    assert sum(x*x for x in M.entries())<A(t)**2
def rowmax(M,t):
    assert all(sum(x*x for x in row)<A(t)**2 for row in M.tolist())
def read(name):
    return [[A(int(w)) for w in row.split()] for row in (base/name).read_text().splitlines()]
def products(a,b):
    # For columns u of a and v of b, D_i(u,v)=u_i.v_i and Q_ij(u,v).
    ax=a.tolist(); bx=b.tolist()
    left=[T(Mat(ax[3*i:3*i+3])) for i in range(n)]
    right=[Mat(bx[3*i:3*i+3]) for i in range(n)]
    on=[x*y for x,y in zip(left,right)]
    cross=[((left[i]*right[j]+left[j]*right[i]-(on[i]+on[j])*v)/2).entries()
           for (i,j),v in zip(pairs,dots)]
    return Mat([x.entries() for x in on]),Mat(cross)
def cross3(X):
    W=Mat(3,m); U=Mat(n,m)
    for i,row in enumerate(X.tolist()):
        for j,w in enumerate(row):
            U[i,3*i+j]=w
            W[(j+1)%3,3*i+j]=row[(j+2)%3]
            W[(j+2)%3,3*i+j]=-row[(j+1)%3]
    return U,W
def raw(X):
    U,W=cross3(X)
    a=X*T(X); b=[]; dots=[]
    g=Mat(m,1); L=Mat(p,m); stress=Mat(m,m)
    for index,(i,j) in enumerate(pairs):
        t=a[i,j]
        assert 2-2*t>A('.56')
        z=1/(2-2*t).sqrt()
        dots.append(t); b.append(z)
        for col in range(3):
            for r,l in ((i,j),(j,i)):
                f=3*r+col
                g[f,0]+=z**3*(X[l,col]-t*X[r,col])
                L[index,f]=X[l,col]
                stress[f,f]-=z**3*t/2
                stress[f,3*l+col]+=z**3/2
    return U,W,stress,L,b,dots,g
if len(sys.argv)>2 or (len(sys.argv)==2 and sys.argv[1] not in ('candidate','second')):
    raise ValueError('Specify candidate or second')
second=len(sys.argv)==2 and sys.argv[1]=='second'
def normalize(rows):
    assert len(rows)==n and all(len(r)==3 for r in rows)
    return Mat([[a/sum(b*b for b in r).sqrt() for a in r] for r in rows])
P=normalize(read('reference.txt'))
energy=sum(raw(P)[4])
ctx.prec=180
if second:
    X=normalize(read(root/'second.txt'))
    basis=read(root/'second-basis.txt')
    wit=root/'saddle-witness.xz'
    rho=A('6.989')
    R,dist,tau2=map(A,('.15','.14999','.3962'))
    gamma,cost,alpha=map(A,('12','.290','.275'))
    mu=A(0)
    sh=A('1.88')
    qt=['.65','.90','1.76','2.26','1.75','2.04','4.06']
    a2lim=['4.2','7.5','1.4','1.6']
    a3lim=['17.7','11','14']
else:
    X=Mat(n,3,[x+A(0,'1e-43') for x in P.entries()])
    basis=read('basis.txt')
    wit=root/'witness.xz'
    rho=A('6.99')
    R,dist,tau2=map(A,('.174','.17399','.4595'))
    gamma,cost,alpha=map(A,('11','.342','.125'))
    mu,beta,sh=map(A,('.0001','.0002','1.38'))
    qt=['.70','.76','1.74','2.34','1.75','2.44','3.85']
    a2lim=['4','6.3','1','1']
    a3lim=['13.6','11','10']
U,W,stress,L,b,dots,g0=raw(X)
if second:
    small(g0,'1e-10')
    assert sum(b)-energy>A('.00020946')
pd(T(X)*X-eye(3)*rho);pd(eye(3)*A('7.01')-T(X)*X);pd(W*T(W))
I=eye(m); J=I-T(U)*U
TJ=L*J
K=A('5.5')
AF=J*stress*J+T(U)*U*K
BF=U*K-U*stress*J
Kr=U*stress*T(U)+eye(n)*K
pd(Kr); pd(eye(n)*A('5.501')-Kr)
b2=[w**2 for w in b]; bb=[w.sqrt() for w in b]
Bpair=scale(TJ,b2)
metric=AF+T(Bpair)*scale(Bpair,b)*A('1.5')
assert len(basis)==64 and all(len(row)==39 for row in basis)
ev=[v/(10**15) for v in basis[0]]
V=(J-T(W)*(W*T(W)).inv()*W)*Mat(basis[1:])/(10**15)
Y=cols(V,0,3)
M=hcat(cols(V,3,39),T(U))
lam=ev[3:]+[K]*n
assert all(x>A('.3025') for x in lam)
Z=M*diag([1/w.sqrt() for w in lam])
E=hcat(Y,M)
pd(T(E)*E-eye(60)*A('.9999999'))
pd(T(Z)*metric*Z-eye(s)*A('.9999999'))
print('Verified spanning and transverse curvature',flush=True)

# Ternary polynomials. A polynomial is a dictionary from exponents to columns.
def inds(d):
    return [(a,b,d-a-b) for a in range(d,-1,-1) for b in range(d-a,-1,-1)]
def weight(g):
    return A(factorial(sum(g)))/(factorial(g[0])*factorial(g[1])*factorial(g[2]))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def frommat(keys,mat):
    out={}
    for key,col in zip(keys,T(mat).tolist(),strict=True):
        c=Mat(len(col),1,col)
        out[key]=out[key]+c if key in out else c
    return out
def asmat(poly):return T(Mat([c.entries() for c in poly.values()]))
def normmat(poly,d):return T(Mat([(poly[g]/weight(g).sqrt()).entries() for g in inds(d)]))
def add(*args):
    out={}
    for P in args:
        for key,c in P.items():out[key]=out[key]+c if key in out else c
    return out
def sc(x,P):
    if isinstance(x,list):return frommat(P,scale(asmat(P),x))
    return {i:c*x for i,c in P.items()}
def act(M,P):return frommat(P,M*asmat(P))
def mul(P,Q):
    out={}
    for i,a in P.items():
        v=a.entries()
        for j,c in Q.items():
            key=plus(i,j)
            prod=Mat(len(v),1,[x*y for x,y in zip(v,c.entries())])
            out[key]=out[key]+prod if key in out else prod
    return out
def square(P,M):
    return frommat([plus(i,j) for i in P for j in P],M)
def grad(P,M,Q):
    # M has columns indexed by (monomial of P, hard direction).
    keys=[plus(i,j) for j in Q for i in P]
    prod=T(asmat(Q))*M
    return frommat(keys,T(Mat(len(keys),s,prod.entries())))
def center(P,rr,alpha,dp,qp,dh,qh):
    x=act(Bpair,P)
    u=add(x,sc(b2,square(P,qp)))
    t=add(x,alpha)
    D=square(P,dp)
    t2=mul(t,t);t3=mul(t2,t)
    pu=add(sc(3,t),sc(3,t2),t3)
    pt=add(sc(-3,t),sc(A('-1.5'),t2),sc(3,u),sc(6,mul(u,t)),sc(3,mul(u,t2)))
    pair=add(mul(u,pu),sc(A('-1.5'),t2),sc(A('-.5'),t3))
    Ed=add(act(Mat([[1]*m]),mul(P,act(AF,P))),
           act(Mat([[1]*n]),mul(D,add(act(BF,P),sc(A('.25'),act(Kr,D))))),
           act(Mat([[-1]*n]),mul(rr,add(act(U,P),sc(A('.5'),D)))),act(Mat([b]),pair))
    G=add(sc(2,act(T(Z)*AF,P)),act(T(BF*Z),D),
          sc(2,grad(P,dh,add(act(BF,P),sc(A('.5'),act(Kr,D)),sc(A('-.5'),rr)))),
          act(-T(U*Z),rr),act(T(Bpair*Z),sc(b,add(pu,pt))),grad(P,qh,sc([2*z**3 for z in b],pu)))
    return Ed,G,t,u,D

# Build the quadratic correction in the transverse variables.
dy,qy=products(Y,Y)
dz,qz=products(Y,Z)
du,qu=products(Y,T(U))
x=Bpair*Y; Xh=Bpair*Z
xx=Mat([[u*v for u in row for v in row] for row in x.tolist()])
ay=scale(qy,b2)+xx*A('1.5')
def symrows(A,k):
    return Mat([[(r[i*k+j]+r[j*k+i])/2 for i in range(k) for j in range(k)] for r in A.tolist()])
def repeated(v,w):
    return Mat([[a*b for a in vr for b in wr] for vr,wr in zip(v.tolist(),w.tolist(),strict=True)])
def deriv(N,d1,q1):
    w=N.ncols()
    r=T(BF*N)*dy+T(Bpair*N)*scale(ay+xx,[3*f for f in b])
    def outer(H,C):
        out=[[] for _ in range(w)]
        rows=(T(H)*C).tolist()
        for j in range(w):
            out[j]=[row[a*w+j] for row in rows for a in range(3)]
        return Mat(out)
    r+=outer(BF*Y,d1)*2+outer(x,scale(q1,[6*f**3 for f in b]))
    return symrows(r,3)
Rrad=deriv(T(U),du,qu)-dy*K
Rh=-(deriv(Z,dz,qz)-T(U*Z)*Rrad)/2
Rr=Z*Rh
keys=[plus(a,b0) for a in inds(1) for b0 in inds(1)]
pp=add(frommat(inds(1),Y),frommat(keys,Rr))
rr=frommat(keys,Rrad); auxiliary=frommat(keys,ay)
dp,qp=products(asmat(pp),asmat(pp))
dh,qh=products(asmat(pp),Z)
Ed,G,t,u,Dp=center(pp,rr,auxiliary,dp,qp,dh,qh)
assert max(map(sum,Ed))==10 and set(map(sum,G))==set(range(1,9))
pd(eye(60)*A('1.000001')-T(E)*E)
for ii0,lim in enumerate(qt[:2],1): rowmax(normmat(t,ii0),lim)
assert max(map(sum,t))==2
rowmax(Bpair*M,qt[2])
dr,qr=products(Rr,Z)
def stack(a):return Mat(a.nrows()*a.ncols()//s,s,a.entries())
qscale=[w.sqrt()*w*w*2 for w in b]
cap(stack(scale(qz,qscale)),qt[5])
cap(stack(scale(qr,qscale)),qt[6])
dm,qm=products(M,Z)
cap(scale(qm,[v**2*v.sqrt() for v in b]),qt[3])
del qm,dm
cap(scale(repeated(Bpair*M,Xh),bb),qt[4])
print('Verified pair and row norms',flush=True)
dzz,qzz=products(Z,Z)
Xsq=repeated(Xh,Xh)
core=T(BF*Z)*dzz+T(Xh)*(scale(qzz,[3*w**3 for w in b])+scale(Xsq,[A('2.5')*w for w in b]))
def vcat(*args):
    return Mat([row for a in args for row in a.tolist()])
def rowblock(A,start,end):return Mat(A.tolist()[start:end])
def prodpol(P,Q,f):
    out={}
    for i,x in P.items():
        for j,y in Q.items():
            k=plus(i,j)
            z=f(x,y)
            out[k]=out[k]+z if k in out else z
    return out
def polycols(P,d):
    return [P[i]/weight(i).sqrt() for i in inds(d)]
def polystack(P,d):
    return vcat(*polycols(P,d))
def contract(P,C):
    # Rows of C index coefficients of a form, flattened in (soft,hard) order.
    return {g:Mat(C.nrows(),s,[x for r in C.tolist() for x in r[i*s:(i+1)*s]]) for i,g in enumerate(P)}
def linear(P,f):return {i:f(x) for i,x in P.items()}
def diagprod(P,Q):
    return prodpol(P,Q,lambda v,w:scale(w,v.entries()))
def sym(a):return (a+T(a))/2

t1,t2lim,x1,q1lim,x2lim,g1lim,g2lim=map(A,qt)
assert t1*R+t2lim*R*R+x1*(R+sh*R*R)<1
if second:
    cap(diag([1/z.sqrt() for z in lam])*Rh,sh)
else:
    tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
    assert sorted(tau)==list(range(n)) and all(tau[tau[i]]==i for i in range(n))
    gram=X*T(X)
    diff=Mat([[gram[tau[i],tau[j]]-gram[i,j] for i,j in pairs]])
    
    # Among the two candidate labellings choose the smaller Procrustes distance.
    normal=Mat([[2382255],[7882202],[5674130]])
    O=eye(3)-normal*T(normal)*2/(T(normal)*normal)[0,0]
    reflected=Mat([X.tolist()[i] for i in tau])*O
    delta=Mat([(reflected-X).entries()])
    assert (delta*T(delta))[0,0]<A('.01146')
    assert (delta*T(delta))[0,0]>A('.01144')
    S=T(X)*reflected
    pd((S+T(S))/2)
    small((S-T(S))/2,'1e-5')
    assert A('.01144')-4*A('1e-5')>A('.106')**2
    assert (delta*Y)[0,0]<A('-.1065')
    small(delta*cols(E,1,60),'.0102')
    start=A('-.072')
    assert A('.1065')*(-start)>A('.01146')/2+A('.0102')*R
    # Quadratic correction in the M basis.
    shift=frommat(keys,diag([1/v.sqrt() for v in lam])*Rh)
    norm2=prodpol(shift,shift,lambda a,b:T(a)*b)
    for g,v in norm2.items():
        lim={(4,0,0):'.84',(2,2,0):'.31',(2,0,2):'.46',(0,4,0):'.80',
             (0,0,4):'.80',(0,2,2):'5.91'}.get(g,'1e-10')
        assert abs(v[0,0])<A(lim)
    assert A('.8')+(A('5.91')-A('1.6'))/4+A('1e-8')<A('1.38')**2
# Eliminate H by completing the square with the full ternary gradient.
Jc=add(Ed,sc(-1/(4*alpha),prodpol(G,G,lambda v,w:T(v)*w)))
assert min(map(sum,Jc))>=2 and max(map(sum,Jc))<=16
def saddle_test():
    # Keep F(y^2)+y0*y2 H(y^2), bound the remaining parity classes absolutely.
    F={(0,0,0):A('.0001894')};H={};tiny=A(0)
    for (i,j,k),v in Jc.items():
        w=v[0,0]
        if j%2 or (i+k)%2:tiny+=abs(w)*R**(i+j+k)
        else:(H if i%2 else F)[i//2,j//2,k//2]=w
    assert tiny+A('1e-10')*R<A('.00000006')
    HH=prodpol(H,H,lambda a,b:a*b)
    D=add(prodpol(F,F,lambda a,b:a*b),{(i+1,j,k+1):-v for (i,j,k),v in HH.items()})
    for P0,degree in [(F,8),(D,16)]:
        Q={g:v*R**(2*sum(g))/(comb(degree,sum(g))*weight(g)) for g,v in P0.items()}
        assert max(map(sum,Q))<=degree
        for d in range(degree+1):
            for i,j,k in inds(d):
                ss=A(0)
                for a in range(i+1):
                    for b0 in range(j+1):
                        for c in range(k+1):
                            ss+=Q.get((a,b0,c),A(0))*comb(i,a)*comb(j,b0)*comb(k,c)
                assert ss>0
if second:saddle_test()
else:
    tiny2=sum(abs(v[0,0])*R**(sum(g)-2) for g,v in Jc.items() if g[1]%2 or g[2]%2)
    assert tiny2<A('1e-9')
    for g in [(2,0,0),(0,2,0),(0,0,2)]: Jc[g][0,0]-=beta+A('1e-9')
    def center_test():
        # Coordinates are x=y_0 and (y_1^2,y_2^2) on a triangle of size R^2-x^2.
        degree=8
        mons=[(i,j) for i in range(degree+1) for j in range(degree-i+1)]
        def coeff(i,j,a,b):
            if i>a or j>b:return A(0)
            return A(comb(a,i)*comb(b,j))/(comb(degree,i+j)*comb(i+j,i))
        Bc=Mat([[coeff(i,j,a,b) for i,j in mons] for a,b in mons])
        arrays={}
        for j,k in mons:
            start_i=2 if j+k==0 else 0
            arrays[j,k]=[Jc[i,2*j,2*k][0,0] for i in range(16-2*(j+k),start_i-1,-1)]
        def horner(t,co):
            y=A(0)
            for v in co:y=y*t+v
            return y
        parts=1024
        dx=(R-start)/parts
        vals=[]
        for idx in range(parts):
            x=start+(idx+A('.5'))*dx+A(0,dx/2)
            q=R*R-x*x
            f=horner(x,arrays[0,0])
            assert f>0
            vals.append([f*x*x]+[horner(x,arrays[j,k])*q**(j+k) for j,k in mons[1:]])
        z=Mat(vals)*T(Bc)
        assert all(v>0 for row in z.tolist() for v in row[1:])
    center_test()
print('Checked the reduced polynomial on the soft ball.',flush=True)

# The hard quadratic A2(y), omitting its constant term. All row squares retained.
t2=mul(t,t)
pu=add(sc(3,t),sc(3,t2),mul(t2,t))
Jp=contract(pp,dh)
Gv=linear(contract(pp,qh),lambda D:scale(D,[2*e for e in b2]))
Vbase=add(act(BF,pp),sc(A('.5'),act(Kr,Dp)),sc(A('-.5'),rr))
Vpart=add(sc(A('4.5'),t),sc(3,t2),sc(3,u),sc(3,mul(t,u)))
Vmix=add(sc(3,Gv),diagprod(add(sc(6,t),sc(3,t2)),Gv))
def slices(P,coeff):
    e=act(T(coeff),P)
    return linear(e,lambda v:Mat(s,s,v.entries()))
A2=add(linear(Jp,lambda J:sym(T(J)*BF*Z)*2),
       slices(Vbase,dzz),prodpol(Jp,Jp,lambda A,B:T(A)*Kr*B),
       slices(sc([x**3 for x in b],pu),qzz),
       linear(Vmix,lambda G:sym(T(G)*scale(Xh,b))),
       slices(sc(b,Vpart),Xsq))
assert set(map(sum,A2))==set(range(1,7))
for d,lim in enumerate(a2lim,3): cap(polystack(A2,d),lim)
print('Checked transverse quadratic tails.',flush=True)


# Coefficient of z^2 w. First row block uses y_i z; subsequent blocks w_i z.
def signed_witness():
    with lzma.open(wit,'rt') as f:
        D=Mat([[int(a) for a in line.split()] for line in f])/(10**7)
    assert D.nrows()==60*s and D.ncols()==s
    rows=D.tolist()
    blocks=[]
    for j,g in enumerate(inds(1)):
        P=Mat(rows[j*s:(j+1)*s])
        blocks.append(P-sym(P)+A2[g]/2)
    Cy=T(vcat(*blocks))
    # Repair the proposed pure cubic through cyclic coefficient averaging.
    L=[v.sqrt() for v in lam]
    raw=core.tolist()
    res=[[[raw[i][j*s+k]-2*rows[(i+3)*s+j][k]/L[i] for k in range(s)]
          for j in range(s)] for i in range(s)]
    Cw=T(Mat([[rows[(i+3)*s+j][k]+L[i]*(res[i][j][k]+res[j][k][i]+res[k][i][j]+res[i][k][j]+res[k][j][i]+res[j][i][k])/12
              for k in range(s)] for i in range(s) for j in range(s)]))
    return Cy,Cw
Cy,Cw=signed_witness()
dM,qM=products(M,Z)
qB=scale(qM,[w**2*w.sqrt() for w in b])
xB=scale(repeated(Bpair*M,Xh),bb)
# Gram of the structured factors on w (tensor) z.
VV=vcat(qB,xB,dM,Cw)
print('Forming the joint Gram matrix.',flush=True)
gramV=VV*T(VV)
del VV,qB,xB,dM,qM,Cw
nv=2*p+n
V0=rowblock(cols(gramV,0,nv),0,nv)
# Terms of transverse degree three with positive soft degree.
qc=diagprod(add(sc(6,t),sc(3,t2)),{(0,0,0):Xh})
xc=add(diagprod(add(sc(3,t),u),{(0,0,0):Xh}),sc(3,Gv),sc(3,diagprod(t,Gv)))
zeroQ=Mat(s,p);zeroD=Mat(s,n)
def cubic_parts(E):
    return linear(E,lambda X:T(scale(X,bb)))
Qcoef,Xcoef=cubic_parts(qc),cubic_parts(xc)
Dcoef=linear(Jp,lambda J:T(J)*Kr)
A3={g:hcat(Qcoef.get(g,zeroQ),Xcoef.get(g,zeroQ),Dcoef.get(g,zeroD))
    for g in set(Qcoef)|set(Xcoef)|set(Dcoef)}
assert set(map(sum,A3))==set(range(1,5))
def transverse_cubic():
    for d,lim in enumerate(a3lim,2):
        u=polystack(A3,d)
        if d==2:
            pd(eye(u.nrows())*(A(lim)**2)-(u*V0)*T(u))
        else:
            assert sum(a*b for a,b in zip(u.entries(),(u*V0).entries()))<A(lim)**2
transverse_cubic()
print('Checked transverse cubic tails.',flush=True)
# Low-rank fourth-order matrix B = gamma I + A^T diag(I,-I) A.
# Eliminate this block using a 420 x 420 system.
def lmi():
    I=eye(p)
    F=vcat(hcat(I*A('1.5'),I,Mat(p,n+s)),hcat(I*A('1.5'),Mat(p,p+n+s)))
    M=vcat(hcat(Mat(s,nv),eye(s)),hcat(polystack(A3,1)/2,Mat(3*s,s)))
    GI=F*gramV*T(F)
    P0=rowblock(cols(GI,0,p),0,p)+I*gamma
    Q0=rowblock(cols(GI,0,p),p,2*p)
    R0=rowblock(cols(GI,p,2*p),p,2*p)-I*gamma
    Pinv=P0.inv()
    Sch=R0-Q0*Pinv*T(Q0)
    pd(-Sch)
    allcross=M*gramV*T(F)
    K1=cols(allcross,0,p)
    K2=cols(allcross,p,2*p)-K1*Pinv*T(Q0)
    adjustment=(M*gramV*T(M)-K1*Pinv*T(K1)-K2*Sch.inv()*T(K2))/gamma
    yblocks=vcat(*[hcat(*[A2[plus(i,j)]/(1 if i==j else 2) for j in inds(1)]) for i in inds(1)])
    main=vcat(hcat(eye(s)*cost,Cy),hcat(T(Cy),yblocks+eye(3*s)*gamma))
    pd(main-adjustment)
lmi()
print('Checked joint quadratic, cubic and quartic comparison.',flush=True)

# Scalar budget.
if not second:
    assert A('1.000001')*(1+2*sh**2*R**2)<A('1.15') and A('1.000001')*2/A('.55')**2<7
    assert beta>A('1.15')*mu
for idx in range(5000):
    lo=idx*R/5000
    r=(idx+1)*R/5000
    c=(R**2-lo**2).sqrt()+sh*r*r
    mt=t1*r+t2lim*r*r
    mx=x1*c
    g=g1lim*r+g2lim*r*r
    L2=sum(A(v)*r**d for d,v in enumerate(a2lim,3))
    L3=sum(A(v)*r**d*c for d,v in enumerate(a3lim,2))
    L45=(3*mt+mx)*q1lim*x2lim*c*c+g*mx*x2lim*c
    assert A('.9999999')-cost-gamma*(r*r+c*c)-L2-L3-L45>alpha+7*mu
sd=A('.9999999')*R*R
assert (dist+A('1e-40'))**2<sd
assert 3*(tau2+A('1e-40'))**2<rho**2
assert (tau2+A('1e-40'))**2<sd*(rho-sd/2)
assert (A('14.02').sqrt()+R/A(2).sqrt())**2<15
print('Certified strict excess .00002' if second else 'Certified two-copy growth .0001',
      'for displacement',float(dist),'or Gram radius',float(tau2))
