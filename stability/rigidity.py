"""Contract the first bound of the 52-product aggregate test. Run after aggregate.py."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'extend21'))
from algebra import *
s=60
with lzma.open(here/'rigidity.xz','rt') as f:data=json.load(f)
assert len(data)==m+1 and all(len(r)==s for r in data)
R,eta,gamma,h,k,w,nu=map(A,('.259','.999999','7.2','.95','13','3.9','.225'))
C=[v>A('.55') for v in dots]
assert sum(C)==52 and all(c or t<A('.55') for c,t in zip(C,dots,strict=True))
lam=[A(v)/10**10 for v in data[0]]
assert all(v>0 for v in lam)
M=(eye(m)-T(W)*(W*T(W)).inv()*W)*Mat(data[1:])/10**10
Z=M*diag([1/v.sqrt() for v in lam])
pd(T(M)*M-eye(s)*eta)
core=[w if c else A(0) for c in C]
metric_h=h*(metric+(k-K)*T(U)*U)+T(TJ)*scale(TJ,core)-I
pd(T(Z)*metric_h*Z-eye(s)*eta)
rowmax(Bpair*M,2*nu/R)
def cubic():
    d,q=products(Z,Z)
    zz=Bpair*Z
    sq=repeated(zz,zz)
    base=h*(T((BF+(k-K)*U)*Z)*d+T(zz)*(scale(q,[3*z**3 for z in b])+scale(sq,[A('2.5')*z for z in b])))
    coef=(base+2*T(TJ*Z)*scale(q,core)).tolist()
    a=[1/v for v in lam]
    f=[v.sqrt()/4 for v in a]
    def place(i,j,k):
        z=coef[i][j*s+k]+coef[i][k*s+j]+coef[j][i*s+k]+coef[j][k*s+i]+coef[k][i*s+j]+coef[k][j*s+i]
        return z*f[i]/(a[i]+a[j]+a[k])
    return T(Mat([[place(i,j,k) for k in range(s)] for i in range(s) for j in range(s)]))
def comparison():
    d,q=products(M,Z)
    z=scale(q,[v**2*v.sqrt() for v in b])
    x=scale(repeated(Bpair*M,Bpair*Z),bb)
    Y=vcat(z,x,d,cubic())
    Gram=Y*T(Y)
    t=2*p+n
    B0=rowblock(cols(Gram,0,t),0,t)
    CL=rowblock(cols(Gram,0,t),t,t+s)
    CC=rowblock(cols(Gram,t,t+s),t,t+s)
    pd(B0)
    # J is allowed to be indefinite.
    F=eye(p)*h*A('1.5')
    D=diag([u/v**5-h*nu for u,v in zip(core,b,strict=True)])
    J0=vcat(hcat(D,F,Mat(p,n)),
            hcat(F,eye(p)*h*(1-nu),Mat(p,n)),
            hcat(Mat(n,2*p),h*(Kr+(k-K)*eye(n))/4))
    pd(gamma*B0+B0*J0*B0)
    loss=(CC-CL*(eye(t)*gamma+J0*B0).inv()*J0*T(CL))/gamma
    pd(eye(s)*(eta-gamma*R**2)-loss)
comparison()
print('PASS. At aligned distance <= .2589, E <= U implies squared distance < 3.9 times the core sum.')
assert A('.2589')**2<eta*R**2 and 2*nu<1
budget=A('.01130')
assert A('.458')*3/A('6.99')<A('6.99')
assert A('.458')<A('.2589')**2*(A('6.99')-A('.2589')**2/2)
assert budget*w<A('.20999')**2
print('PASS. Squared Gram distance < .458 and core sum <= .01130 imply entry under E <= U.')
