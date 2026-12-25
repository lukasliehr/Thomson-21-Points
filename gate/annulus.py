"""Annulus around the exchange table via a matrix polynomial in three soft modes.

The construction through A2 and A3 adapts extend21/verify.py. Here the
Schur complement removes every lifted hard monomial at once, leaving a
57 by 57 matrix whose smallest eigenvalue is bounded over the entire ball.
"""
import sys,time
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'extend21'))
from algebra import *
start=time.monotonic()
def note(*msg):
    print(round(time.monotonic()-start,1),*msg,flush=True)
with lzma.open(root/'anchor.xz','rt') as f:witness=json.load(f)
basis=witness['basis']
wit=here/'transverse.xz'
rho=A('6.99')
R=A('.245')
dist=A('.24499')
gram_limit=A('.6462')
gamma,alpha,reserve=map(A,('10','.023','.002'))
a0,b0=A('.22'),A('.45')
a2lim=[18,66,27,197,38,40,33,109]
a3lim=[21,87,17,22,20,76]
glim=list(map(A,('2.4','3.8','4.4','21')))
tlim=list(map(A,('.674','.744','.781','4.43')))
slim=list(map(A,('1.35','1.5','8.8')))
xlim=A('1.733')
assert gram_limit**2*3/rho<rho
assert gram_limit**2<dist**2*(rho-dist**2/2)
assert dist**2<A('.9999999')*R**2
assert len(basis)==64 and all(len(row)==39 for row in basis)
ev=[A(v)/(10**13) for v in basis[0]]
V=(J-T(W)*(W*T(W)).inv()*W)*Mat(basis[1:])/(10**13)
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
def unpack(key,w):
    out={tuple(g):Mat(w,1,vals)/(10**13) for g,vals in witness[key]}
    assert set(out)==set(inds(2)+inds(3)+inds(4))
    return out
# Use exact membership in the transverse span, even after input rounding.
shift=act(T(M),unpack('p',m))
pp=add(frommat(inds(1),Y),act(M,shift))
rr=unpack('rr',n)
auxiliary=unpack('alpha',p)
Xh=Bpair*Z
dp,qp=products(asmat(pp),asmat(pp))
dh,qh=products(asmat(pp),Z)
Ed,G,t,u,Dp=center(pp,rr,auxiliary,dp,qp,dh,qh)

assert max(map(sum,Ed))==20 and max(map(sum,G))==16
assert max(map(sum,t))==4
for d,lim in enumerate(tlim,1):rowmax(normmat(t,d),lim)
rowmax(Bpair*M,xlim)
dzz,qzz=products(Z,Z)
Xsq=repeated(Xh,Xh)
core=T(BF*Z)*dzz+T(Xh)*(scale(qzz,[3*w**3 for w in b])+scale(Xsq,[A('2.5')*w for w in b]))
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

# Turn even powers into Bernstein coefficients on the positive triangle.
def triangular(Jc,degree):
    allowed=lambda g:g[1]%2==g[2]%2==0
    assert max(map(sum,Jc))<=2*degree
    tiny=sum(abs(w)*R**sum(g) for g,w in Jc.items() if not allowed(g))
    assert tiny<A('1e-10')
    mons=[(i,j) for i in range(degree+1) for j in range(degree-i+1)]
    def coeff(i,j,a,b):
        if i>a or j>b:return A(0)
        return A(comb(a,i)*comb(b,j))/(comb(degree,i+j)*comb(i+j,i))
    Bc=Mat([[coeff(i,j,a,b) for i,j in mons] for a,b in mons])
    arrays={}
    for j,k in mons:
        arrays[j,k]=[Jc.get((i,2*j,2*k),A(0)) for i in range(2*(degree-j-k),-1,-1)]
    def horner(t,co):
        y=A(0)
        for v in co:y=y*t+v
        return y
    parts=2048
    dx=2*R/parts
    vals=[]
    for idx in range(parts):
        x=-R+(idx+A('.5'))*dx+A(0,dx/2)
        q=R*R-x*x
        vals.append([horner(x,arrays[j,k])*q**(j+k) for j,k in mons])
    z=Mat(vals)*T(Bc)
    print('Reduced polynomial lower bound',min(x.lower() for x in z.entries()),flush=True)
    assert all(v>tiny for v in z.entries())
def center_test():
    # Keep a small reserve of transverse energy for the innermost sphere.
    Gm=asmat(G)
    GG=(T(Gm)*Gm).tolist()
    Jc={k:v[0,0] for k,v in Ed.items()}
    Jc[0,0,0]=A('.00000627')+A('.000005')
    for g in [(2,0,0),(0,2,0),(0,0,2)]:Jc[g]-=A('.0005')
    for i,x in enumerate(G):
        for j,y in enumerate(G):
            k=plus(x,y)
            Jc[k]=Jc.get(k,A(0))-GG[i][j]/(4*alpha)
    triangular(Jc,16)
def shift_test():
    # For each homogeneous correction check its squared norm on |y|=1.
    for d,lim in enumerate(slim,2):
        part={i:v for i,v in shift.items() if sum(i)==d}
        sq=prodpol(part,part,lambda x,y:(T(x)*y)[0,0])
        odd=sum(abs(v) for i,v in sq.items() if any(j%2 for j in i))
        assert odd<A('1e-4')
        even={tuple(k//2 for k in i):v for i,v in sq.items() if all(j%2==0 for j in i)}
        degree=128
        for g in inds(degree):
            value=A(0)
            for i,v in even.items():
                a=comb(g[0],i[0])*comb(g[1],i[1])*comb(g[2],i[2])
                value+=v*a/(comb(degree,d)*weight(i))
            assert value+odd<lim*lim,(d,g,value)
    smallr=A('.10')
    delta=sum(v*smallr**d for d,v in enumerate(slim,2))
    assert reserve*A('.3025')*((A('.162')**2/A('1.000001')-smallr**2).sqrt()-delta)**2>A('.000005')
    assert A('.162')**2/A('1.000001')-smallr**2>delta**2
pd(eye(60)*A('1.000001')-T(E)*E)
shift_test()
center_test()
print('Checked the reduced polynomial and corrections.',flush=True)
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

assert set(map(sum,A2))==set(range(1,13))
for d,lim in enumerate(glim,1):cap(polystack(linear({i:v for i,v in Gv.items() if sum(i)==d},lambda v:scale(v,bb)),d),lim)
for d,lim in enumerate(a2lim[2:],7):cap(polystack(A2,d),lim)
note('Checked quadratic tails.')

def signed_witness():
    with lzma.open(wit,'rt') as f:
        D=Mat([[int(a) for a in line.split()] for line in f])/(10**8)
    assert D.nrows()==s*s and D.ncols()==s
    rows=D.tolist()
    # Repair the proposed pure cubic through cyclic coefficient averaging.
    L=[v.sqrt() for v in lam]
    raw=core.tolist()
    res=[[[raw[i][j*s+k]-2*rows[i*s+j][k]/L[i] for k in range(s)]
          for j in range(s)] for i in range(s)]
    Cw=T(Mat([[rows[i*s+j][k]+L[i]*(res[i][j][k]+res[j][k][i]+res[k][i][j]+res[i][k][j]+res[k][j][i]+res[j][i][k])/12
              for k in range(s)] for i in range(s) for j in range(s)]))
    return Cw
Cw=signed_witness()
dM,qM=products(M,Z)
qB=scale(qM,[w**2*w.sqrt() for w in b])
xB=scale(repeated(Bpair*M,Xh),bb)
nv=2*p+n
lift=vcat(qB,xB,dM)
del qB,xB,dM,qM
V0=lift*T(lift)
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

assert set(map(sum,A3))==set(range(1,9))
def transverse_cubic():
    # The nonzero singular values squared of u L are those of u sqrt(V0).
    pd(V0)
    for d,lim in enumerate(a3lim[2:],5):
        z=polystack(A3,d)*V0
        pd(V0*(A(lim)**2)-T(z)*z)
transverse_cubic()
note("Checked cubic tails.")

def scalar():
    def rownorm(Q):return [sum(x*x for x in row).sqrt() for row in Q.tolist()]
    def table(P,d):return list(zip(*(rownorm(normmat(P,k)) for k in range(d,5))))
    def horner(x,coeff):
        v=A(0)
        for c in reversed(coeff):v=c+x*v
        return v
    xper=rownorm(Bpair*M)
    sx=act(Bpair*M,shift)
    tx=add(sc(3,t),sc(-1,sx))
    axes=list(zip(xper,table(sx,2),table(tx,1),strict=True))
    assert len(axes)==p
    parts=500
    losses=[]
    for i in range(parts):
        lo=R*i/parts
        r=R*(i+1)/parts
        base=(R**2-lo**2).sqrt()
        c=base+r**2*horner(r,slim)
        tcap=r*horner(r,tlim)
        penalty=[]
        for w,xx,tt in axes:
            x=w*base+r**2*horner(r,xx)
            q=w*base+r*horner(r,tt)
            assert tcap+x<1
            rest=1-b0-q**2/(4*a0)
            assert rest>0
            penalty.append((x*x/(4*rest)).upper())
        z=r*horner(r,glim)
        loss=max(penalty)*z*z+r**7*horner(r,a2lim[2:])+c*r**5*horner(r,a3lim[2:])
        losses.append(loss.upper())
    note('Maximum scalar loss',max(losses))
    return max(losses)
loss=scalar()

def complement():
    # H=gamma J_0^{-1}+V0, with negative inertia 210.
    I=eye(p)
    det=-a0*b0-A('2.25')
    Inv=vcat(hcat(I*(b0/det),I*(-A('1.5')/det),Mat(p,n)),
             hcat(I*(-A('1.5')/det),I*(-a0/det),Mat(p,n)),
             hcat(Mat(n,2*p),Kr.inv()*4))
    H=V0+Inv*gamma
    P=rowblock(cols(H,p,nv),p,nv)
    B=rowblock(cols(H,p,nv),0,p)
    N=rowblock(cols(H,0,p),0,p)
    pd(P)
    pd(B*P.inv()*T(B)-N)
    note('Verified quartic inertia.')
    # W=Cw+gamma Sigma^t, Sigma=sigma tensor I_s.
    # Return coefficients of Sigma^t X^t as num_monomials stacked blocks.
    def cross(X):
        U=T(asmat(shift))
        return T(Mat([(U*Mat(s,s,row)).entries() for row in X.tolist()]))
    zero=(0,0,0)
    keys=[g for d in range(5) for g in inds(d)]
    assert list(shift)==keys[4:]
    F=vcat(Cw*T(lift),Mat(3*s,nv),cross(lift)*gamma)
    D=vcat(Mat(s,nv),*[A3[g]/2 for g in keys[1:]])
    note('Eliminating transverse products.')
    T0=F+D*V0
    # (W+D L)(W+D L)^t-W W^t = D F^t + T0 D^t.
    J0=((T0*H.inv())*T(T0)-D*T(F)-T0*T(D))/gamma
    Q={g:v for g,v in A2.items() if sum(g)<=6}
    Q[zero]=T(Z)*metric*Z-Cw*T(Cw)/gamma
    for g in inds(1):Q[plus(g,g)]+=eye(s)*gamma
    # The gamma ||sigma||^2 term cancels from the Schur complement.
    C=cross(Cw).tolist()
    for i,g in enumerate(shift):
        Q[g]-=2*sym(Mat(C[i*s:(i+1)*s]))
    note('Collecting the matrix polynomial.')
    for i,g in enumerate(keys):
        rows=[[J0[i*s+v,k] for k in range(len(keys)*s)] for v in range(s)]
        for j,h in enumerate(keys):
            a=plus(g,h)
            block=Mat([r[j*s:(j+1)*s] for r in rows])
            Q[a]=Q[a]+block if a in Q else block
    assert len(Q)==165
    return Q

def interpolate(Q,step=A('.023')):
    # The entire cell intersecting the ball has radius at most R+sqrt(3) step.
    bounds=[24,33,120,165,340,270,5150]
    for ax in range(3):
        coeff={}
        for g,v in Q.items():
            k=g[ax]
            if k>=2:
                e=list(g); e[ax]-=2
                coeff[tuple(e)]=v*(k*(k-1))
        assert set(map(sum,coeff))==set(range(len(bounds)))
        for d,t in enumerate(bounds):cap(polystack(coeff,d),t)
    size=R+A(3).sqrt()*step
    curvature=sum(size**d*t for d,t in enumerate(bounds))
    error=3*step**2*curvature/8
    required=gamma*R**2+alpha+reserve+loss+error
    note('Second derivative bound',curvature,'interpolation error',error,'nodal threshold',required)
    # List includes all corners of all cells intersecting |y| <= R.
    from itertools import product
    count=1
    while not (count-1)*step>R:count+=1
    N=range(-count,count+1)
    pts=[ijk for ijk in product(N,repeat=3)
         if not step**2*sum(max(0,abs(j)-1)**2 for j in ijk)>R**2]
    ex=list(Q)
    # Retain the lower triangle. Every evaluated matrix is symmetric.
    def lower(v):return [a for i,r in enumerate(v.tolist()) for a in r[:i+1]]
    coeff=Mat([lower(Q[g]) for g in ex])
    powers={j:[(step*j)**d for d in range(9)] for j in N}
    stride=128
    note('Checking',len(pts),'grid matrices.')
    for i in range(0,len(pts),stride):
        block=pts[i:i+stride]
        A0=Mat([[powers[a][u]*powers[b][v]*powers[c][w] for u,v,w in ex] for a,b,c in block])
        for h,row in enumerate((A0*coeff).tolist()):
            B=Mat(s,s)
            for k in range(s):
                j=k*(k+1)//2
                for l in range(k+1):B[k,l]=row[j+l]
                B[k,k]-=required
            try: pd(B)
            except Exception:
                note('Nodal test failed',block[h]); raise
        if (i//stride)%8==7:note('Through node',i+len(block))
    note('Verified matrix lower bound throughout the ball.')

if __name__=='__main__':
    Q=complement()
    interpolate(Q)
    note('PASS. E exceeds U on aligned annulus .162 to',dist)
    note('PASS. Off-diagonal Gram norm up to',gram_limit,'implies entry.')
