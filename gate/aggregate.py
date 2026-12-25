"""Extend the aggregate criterion using stability/ell.xz and a new contraction."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'extend21'))
sys.path.insert(0,str(here.parent))
from algebra import *
from stability import verify as st
budget=A('.0144')

def first():
    ct=st.codec.unpack(here.parent/'stability/ell.xz')
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    error=A(0)
    for e in pairs:
        u,v,w=map(st.ball,ct.pair[e]['extra'])
        c=(A('1.5') if e in st.C else A(0))-A('.04')
        error+=abs(w-c)+abs(u-c*st.Z[e]**2)+abs(v+2*c*st.Z[e])
        lo,hi=(st.check16.as_fraction(ct.pair[e][key]) for key in ('lo','hi'))
        if e not in st.C:
            assert lo<=-1 and hi>=st.Q('.792')
        else:
            assert st.ball(lo)<st.Z[e]-A('.120') and (hi>=st.Q('.792') or st.ball(hi)>st.Z[e]+A('.120'))
    assert st.Q('.0144')==st.Q('.120')**2
    B=st.ball(st.check16.verify(ct)['bound'])
    assert B-error>A('167.640288599')
    assert A('167.6416224')-B+A('1.5')*budget+error<A('.04')*A('.574')
    print('PASS. Aggregate .0144 yields squared Gram distance < .574.',flush=True)
first()
s=60
with lzma.open(here/'aggregate.xz','rt') as f:raw=json.load(f)
assert raw[:6]==[13000,700,4350,255,291,4572]
data=raw[6]
assert len(data)==m+1 and all(len(r)==s for r in data)
R,eta,gamma,h,k,w,nu=map(A,('.291','.999999','4.572','.70','13','4.35','.255'))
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
assert A('.574')*3/A('6.99')<A('6.99')
assert A('.574')<A('.29')**2*(A('6.99')-A('.29')**2/2)
assert A('.29')**2<eta*R**2 and 2*nu<1
assert w*budget<A('.2589')**2
# Apply stability/rigidity.py at .2589.
assert A('3.9')*budget<A('.23999')**2
print('PASS. E <= U contracts d < .29 to d < .2589. The earlier rigidity bound gives d < .23999.')
