"""Interval proof for a 21-point Coulomb minimum. Read PROOF.md for the argument.
Requires python-flint 0.8. No floating point input, optimization or eigensolver.
"""
from pathlib import Path
from itertools import combinations
from math import factorial
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=420
base=Path(__file__).resolve().parent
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
tab=read('reference.txt')
assert len(tab)==n and all(len(r)==3 for r in tab)
P=Mat([[a/sum(b*b for b in r).sqrt() for a in r] for r in tab])
_,_,_,_,bp,_,g=raw(P)
small(g,'1e-105')
energy=sum(bp)
N=10**100; lo=(energy*N).floor().unique_fmpz()
assert lo is not None and energy-A('1e-200')>A(lo)/N and energy<A(lo+1)/N
print('Energy floor x10^100 =',lo,flush=True)
ctx.prec=180
X=Mat(n,3,[x+A(0,'1e-43') for x in P.entries()])
U,W,stress,L,b,dots,_=raw(X)
pd(T(X)*X-eye(3)*A('6.99')); pd(W*T(W))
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
basis=read('basis.txt')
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
cap(diag([1/z.sqrt() for z in lam])*Rh,'1.87')
keys=[plus(a,b0) for a in inds(1) for b0 in inds(1)]
pp=add(frommat(inds(1),Y),frommat(keys,Rr))
rr=frommat(keys,Rrad); alpha=frommat(keys,ay)
dp,qp=products(asmat(pp),asmat(pp))
dh,qh=products(asmat(pp),Z)
Ed,G,t,u,Dp=center(pp,rr,alpha,dp,qp,dh,qh)
assert max(map(sum,Ed))==10 and set(map(sum,G))==set(range(1,9))
for d in range(2,11):
    if d<=5:
        print(d,' '.join(str(g)+' %.9g'%float(Ed[g][0,0]) for g in inds(d) if abs(Ed[g][0,0])>A('1e-10')),flush=True)
    else:print(d,'norm',float(sum(w*w for w in normmat(Ed,d).entries()).sqrt()),flush=True)
for degree,v in enumerate(['1e-10','1e-10','3.73','4.71','2.1','2.7','.4','.4'],1):
    cap(normmat(G,degree),v)
print('Center and transverse linear terms verified',flush=True)


# Coarse operator norms for all terms of degree >=5 and quartic mixed terms.
for i,lim in enumerate(['.70','.76'],1):rowmax(normmat(t,i),lim)
for i,lim in enumerate(['.70','.81','.75','.55'],1):rowmax(normmat(u,i),lim)
for i,lim in enumerate(['.65','1.05'],3):cap(normmat(Dp,i),lim)
assert max(map(sum,t))==2 and max(map(sum,u))==4 and max(map(sum,Dp))==4
rowmax(Bpair*M,'1.74')
dr,qr=products(Rr,Z)
def stack(a):return Mat(a.nrows()*a.ncols()//s,s,a.entries())
qscale=[w.sqrt()*w*w*2 for w in b]
cap(stack(scale(qz,qscale)),'2.44')
cap(stack(scale(qr,qscale)),'3.85')
cap(stack(dz),'.37'); cap(stack(dr),'1.04')
dm,qm=products(M,Z)
cap(dm,'1.09')
cap(scale(qm,[v**2*v.sqrt() for v in b]),'2.34')
del qm,dm
cap(scale(repeated(Bpair*M,Xh),bb),'1.75')
print('Verified pair and row norms',flush=True)
dzz,qzz=products(Z,Z)
Xsq=repeated(Xh,Xh)
def H2(v,dx,qx):
    # Coefficient linear in v, quadratic in h from the cubic.
    t=Bpair*v
    C=T(BF*v)*dzz + T(t)*(scale(qzz,[3*w**3 for w in b])+scale(Xsq,[A('7.5')*w for w in b]))
    mixed=(T(dx)*(BF*Z)*2+T(qx)*scale(Xh,[6*w**3 for w in b]))
    return symrows(C+Mat(v.ncols(),s*s,mixed.entries()),s)
cap(stack(H2(Y,dz,qz)),'4.3')
# Cubic in h, distributed over the three possible Euclidean slots.
core=T(BF*Z)*dzz+T(Xh)*(scale(qzz,[3*w**3 for w in b])+scale(Xsq,[A('2.5')*w for w in b]))
def hard_cubic(A):
    a=A.tolist()
    wt=[1/x for x in lam]
    scale=[x.sqrt() for x in lam]
    return Mat([[(a[i][j*s+k]+a[j][k*s+i]+a[k][i*s+j])*scale[i]*wt[i]/(wt[i]+wt[j]+wt[k])
                 for k in range(s)] for i in range(s) for j in range(s)])
cap(hard_cubic(core),'3.6')
print('Verified cubic norms',flush=True)
# y^2 h^2 part. Drop the entire nonnegative squared cross term with Kr.
AA=H2(Rr,dr,qr)
AA+=T(ay+xx)*scale(qzz,[3*w**3 for w in b])
AA+=T(ay*A('4.5')+scale(qy,b2)*3+xx*6)*scale(Xsq,b)
AA+=T(Kr*dy-Rrad)*dzz/2
ac=T(repeated(x,Xh))*scale(qz,[12*w**3 for w in b])
rows=AA.tolist()
mixed=Mat([[rows[i*3+j][k*s+l] for j in range(3) for l in range(s)]
           for i in range(3) for k in range(s)])+ac
pd(eye(3*s)*6+(mixed+T(mixed))/2)
print('Verified quartic lower bound',flush=True)

# Higher-order coefficients for the pair quadratic and cubic in h.
epsilon=A('.11')
def sizes(P,d):
    return [sum(x*x for x in row).sqrt() for row in normmat(P,d).tolist()]
t1,t2=sizes(t,1),sizes(t,2)
u2,u3,u4=sizes(u,2),sizes(u,3),sizes(u,4)
aa=[];xxb=[];cc=[];dd=[];ee=[]
for a,b0,c,d0,e0 in zip(t1,t2,u2,u3,u4):
    T0=a+epsilon*b0
    U0=c+epsilon*d0+epsilon**2*e0
    aa.append(6*a*b0+3*epsilon*b0*b0+T0**3)
    xxb.append(3*(d0+epsilon*e0)+3*(2*a*b0+epsilon*b0*b0)+3*(b0*(a+epsilon*U0)+a*U0))
    cc.append(6*T0+3*epsilon*T0*T0)
    dd.append(6*b0+3*T0*T0)
    ee.append(3*b0+U0)
abstress=Mat(m,m)
for (i,j),a,z,w in zip(pairs,dots,b,aa):
    for col in range(3):
        for r,l in ((i,j),(j,i)):
            f=3*r+col
            abstress[f,f]+=w*z**3/2
            abstress[f,3*l+col]-=w*a*z**3/2
pd(eye(s)*28-T(Z)*abstress*Z-T(Xh)*scale(Xh,[v*w for v,w in zip(b,xxb)]))
for a0,ma in [(cc,'6.1'),(dd,'8.5'),(ee,'6.0')]:
    cap(scale(Xh,[v*w for v,w in zip(a0,bb)]),ma)
# Leading y h^3 via two separate pair contractions.
cap(scale(repeated(x,Xh)*6,bb),'3.7')
cap(scale(repeated(x,Xh)*4+scale(qz,[6*w for w in b2]),bb),'5.5')
print('Verified higher-order contractions',flush=True)
# Scalar enclosure. For x=y_0, separate powers of x alone, then all even
# terms containing y_1^2 but no y_2, then all even terms with y_2^2.
assert min(map(sum,Ed))>=2
tiny=sum(abs(v[0,0]) for (i,j,k),v in Ed.items() if j%2 or k%2)
assert tiny<A('1e-10')
def center_lower(radius,lo,claim,bottom=None):
    chunks=2000
    for step in range(chunks):
        width=(radius-lo)/chunks
        x=lo+(step+A('.5'))*width+A(0,width/2)
        r2=radius**2-x*x
        f=A(0);g=A(0);h=A(0)
        for (i,j,k),v in Ed.items():
            if j%2 or k%2:continue
            u=v[0,0]
            if j+k==0: f+=u*x**(i-2)
            else:
                value=u*x**i
                if j+k>2:
                    # Product y_1^j y_2^k after dividing out the selected square.
                    power=(j+k-2)//2
                    bound=r2.upper()**power
                    value*=bound/2+A(0,bound/2)
                if k: h+=value
                else: g+=value
        m=min(g.lower(),h.lower())
        assert m+(f-m)*x*x/radius**2>claim+tiny,(x,f,g,h,m+(f-m)*x*x/radius**2,claim)
        if bottom is None: assert f>claim+tiny
        else: assert f>claim+tiny or m+(f-m)*x*x/bottom**2>claim+tiny,(x,f,g,h,m+(f-m)*x*x/bottom**2,claim)
def factor(r,c):
    a=A
    q=a('2.34');x2=a('1.75');mx=a('1.74')*c
    g1=a('2.44');g2=a('3.85'); g=g1+g2*r
    k=a('5.501');ds=a('1.09');tt=a('.70')+a('.76')*r
    l2=28+a('6.1')*g2+a('8.5')*g1+k/2*(a('.65')+a('1.05')*r)*ds/a('.55')
    l3=a('3.7')*q+a('5.5')*x2+k*a('.37')*ds
    l3+=r*(a('8.5')*q+6*x2+3*(g2+tt*g)*x2+k*a('1.04')*ds)
    l4=(3+3*r*tt+mx)*q*x2+g*r*a('1.74')*x2
    return a('.9999999')-a('4.3')*r-a('3.6')*c-6*r*r-l2*r**3-l3*r*c-l4*c*c

# Alternative relabelling for the larger Gram ball.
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
assert A('.1065')*A('.066')>A('.01146')/2+A('.0102')*A('.105')
def test(radius,base,mu,fold=False):
    radius=A(radius); base=A(base);mu=A(mu)
    if fold:
        center_lower(radius,A("-.066"),base)
        center_lower(radius,A("-.066"),A(".0065"),A(".075"))
    else: center_lower(radius,-radius,base)
    assert radius<=A('.105')
    assert A('.7')*radius+A('.76')*radius**2+A('1.74')*(radius+A('1.87')*radius**2)<1
    assert A('1.000001')*(1+2*A('1.87')**2*radius**2)<A('1.1')
    assert A('1.000001')*2/A('.55')**2<7
    grad=lambda x:A('1e-10')*(1+x)+A('3.73')*x**2+A('4.71')*x**3+A('2.1')*x**4+A('2.7')*x**5+A('.4')*x**6*(1+x)
    for i in range(150):
        r=radius*(i+1)/150
        lower=radius*i/150
        cmax=(radius**2-lower**2).sqrt()+A('1.87')*r**2
        for j in range(50):
            c=cmax*(j+1)/50
            a=factor(r,c)-7*mu
            b=grad(r)
            h=A('.55')*(cmax*j/50)/r
            val=(A(".0065") if fold and lower>A(".075") else base)-A('1.1')*mu
            assert a>0
            if 2*a*h>b:assert a*h*h-b*h+val>0,(r,c,a,b,h,val)
            else:assert 4*a*val>b*b,(r,c,a,b,h,val)
    print('Verified radius',float(radius),'growth',float(mu),'fold',fold,flush=True)
pd(eye(60)*A('1.000001')-T(E)*E)
test('.08','.00054','.0002')
test('.102','.0012','.0008',True)
# Gram versus aligned Euclidean distance. Allow a 1e-40 shift of Gram center.
pd(eye(3)*A('7.01')-T(X)*X)
assert (diff*T(diff))[0,0]>A('.28314')**2
for r,tau0 in [('.08','.2114'),('.102','.2695')]:
    bound=A(r)**2*A('.9999999')
    g=A(tau0)+A('1e-40')
    assert (A(r)-A("1e-5")+A("1e-40"))**2<bound
    rho=A('6.99')
    assert 3*g*g/rho<rho and g*g<bound*(rho-bound/2)
    assert (A('14.02').sqrt()+A(r)/A(2).sqrt())**2<15
    print('Verified labelled Gram radius',tau0)
print('All checks passed')
