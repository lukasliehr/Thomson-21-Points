"""Contract the affine exchange score. Adapted from extend21/cascade.py."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'extend21'))
from algebra import *
# Replace every occurrence of the auxiliary radial weight.
k=A(14)
metric=metric+(k-K)*T(U)*U
BF=BF+(k-K)*U
Kr=Kr+(k-K)*eye(n)
pd(Kr)
s=60
with lzma.open(here/'affine.xz','rt') as f: factors=json.load(f)
limit=47200
eps=A(limit)/10**6+A('3e-10')
central=A('.23999')
P=X*(T(X)*X).inv()*T(X)
PP=Mat(m,m,[P[i//3,j//3] if i%3==j%3 else 0 for i in range(m) for j in range(m)])
mu=A('7')
eta=A('.999999')
def initial():
    data=json.loads((root.parent/'push/projector/cuts.json').read_text())
    weights=next(d['linear'] for d in data if d['tag']=='Z')
    for (i,j),w in zip(pairs,weights,strict=True):
        assert abs(2**43*P[i,j]+w)<2
    assert A(420)/2**42<A('3e-10')
    # Existing projector argument, with the enlarged input score.
    H=Mat([[x*x,y*y,z*z,A(2).sqrt()*x*y,A(2).sqrt()*x*z,A(2).sqrt()*y*z] for x,y,z in X.tolist()])
    a=A('2.641')
    pd(T(H)*H-eye(6)*a)
    ell=A('7.01')
    u=2*((1-a/ell)*eps).sqrt()
    t=((u+(u*u+4*a.sqrt()*(a.sqrt()+eps)).sqrt())/(2*a.sqrt()))**2-1
    assert 0<t<1
    return eps+ell*(t/(1+(1-t).sqrt()))**2

def cubic(M,Z,lam):
    dz,qz=products(Z,Z)
    zz=Bpair*Z
    sq=repeated(zz,zz)
    core=T(BF*Z)*dz+T(zz)*(scale(qz,[3*w**3 for w in b])+scale(sq,[A('2.5')*w for w in b]))
    C=core.tolist()
    a=[1/v for v in lam]
    h=[v.sqrt()/4 for v in a]
    # Weighted distribution of each symmetric cubic across the three slots.
    def place(i,j,k):
        z=C[i][j*s+k]+C[i][k*s+j]+C[j][i*s+k]+C[j][k*s+i]+C[k][i*s+j]+C[k][j*s+i]
        return z*h[i]/(a[i]+a[j]+a[k])
    return T(Mat([[place(i,j,k) for k in range(s)] for i in range(s) for j in range(s)]))

def step(upper,item):
    xi,R,a,gamma=[A(v)/1000 for v in item[:4]]
    assert upper<eta*R**2 and 0<R<A('.5') and 0<a<A('.5') and xi>1 and gamma>0
    data=item[4]
    assert len(data)==m+1 and all(len(r)==s for r in data)
    lam=[A(v)/10**10 for v in data[0]]
    assert all(v>0 for v in lam)
    M=(eye(m)-T(W)*(W*T(W)).inv()*W)*Mat(data[1:])/10**10
    Z=M*diag([1/v.sqrt() for v in lam])
    pd(T(M)*M-eye(s)*eta)
    pd(T(Z)*(metric+mu*((xi-1)*I-xi*PP))*Z-eye(s)*eta)
    rowmax(Bpair*M,2*a/R)
    C=cubic(M,Z,lam)
    dM,qM=products(M,Z)
    qB=scale(qM,[w**2*w.sqrt() for w in b])
    xB=scale(repeated(Bpair*M,Bpair*Z),bb)
    Y=vcat(qB,xB,dM,C)
    Gram=Y*T(Y)
    del Y,qB,xB,dM,qM,C
    t=2*p+n
    # Invert the small indefinite block by the two Schur complements.
    J=eye(p)
    det=-a*(1-a)-A('2.25')
    Inv=vcat(hcat((1-a)*J,-A('1.5')*J,Mat(p,n)),
             hcat(-A('1.5')*J,-a*J,Mat(p,n)),
             hcat(Mat(n,2*p),4*det*Kr.inv()))/det
    H=rowblock(cols(Gram,0,t),0,t)+gamma*Inv
    positive=rowblock(cols(H,p,t),p,t)
    B=rowblock(cols(H,p,t),0,p)
    negative=rowblock(cols(H,0,p),0,p)
    pd(positive)
    pd(B*positive.inv()*T(B)-negative)
    CL=rowblock(cols(Gram,0,t),t,t+s)
    CC=rowblock(cols(Gram,t,t+s),t,t+s)
    loss=(CC-CL*H.inv()*T(CL))/gamma
    pd(eye(s)*(eta-gamma*R**2)-loss)
    print('Checked radius %d/1000, factor %d/1000'%(item[1],item[0]),flush=True)
    return xi*eps

upper=initial()
for item in factors:upper=step(upper,item)
assert upper<central*central
print('PASS. Under E <= 167.6416224 the rounded Z score <= %d/1000000 implies aligned distance < .23999.'%limit)
