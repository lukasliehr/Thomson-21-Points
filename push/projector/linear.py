"""One rational affine sufficient test per alignment, checked by Arb."""
import json,lzma,sys
from itertools import combinations
from pathlib import Path
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__:raise SystemExit('enable assertions')
ctx.prec=220
here=Path(__file__).resolve().parent
tree=here.parent.parent
def table(path):return [list(map(int,row.split()))for row in path.read_text().splitlines()]
def normalize(t):
    assert len(t)==21 and all(len(r)==3 for r in t)
    return Mat([[A(v)/A(sum(w*w for w in r)).sqrt()for v in r]for r in t])
def identity(k):
    z=Mat(k,k)
    for i in range(k):z[i,i]=1
    return z
def posdef(M):
    n=M.nrows();assert n==M.ncols()
    v=M.tolist()
    for i in range(n):
        if not v[i][i]>0:return False
        for j in range(i+1,n):
            c=v[j][i]/v[i][i]
            for k in range(i+1,j+1):v[j][k]-=c*v[k][i]
    return True
def trunc(q,scale):
    y=q*scale
    k=int((y+A(".5")).lower().floor().unique_fmpz())
    assert abs(y-k)<2
    return k
def one(t,dist,name):
    X=normalize(t);R=X.transpose()*X
    H=X*R.inv()*X.transpose()
    Z=Mat([[x*x,y*y,z*z,A(2).sqrt()*x*y,A(2).sqrt()*x*z,A(2).sqrt()*y*z]for x,y,z in X.tolist()])
    # Check upper bound on eigenvalues of R and lower bound on s_min(Z)^2.
    L=next(A(i)/1000 for i in range(7001,7401) if posdef(identity(3)*(A(i)/1000)-R))
    V=Z.transpose()*Z
    a=next(A(i)/1000 for i in range(2800,2100,-1) if posdef(V-identity(6)*(A(i)/1000)))
    b=(1-a/L).sqrt()
    def condition(k):
        e=(A(k)/10**6+A('3e-10')).sqrt()
        h=2*b*e;z=e**2
        # sqrt(a)*t <= h*sqrt(1+t)+z, t=||M M^T-I||_F
        # Rounding up the larger root in y=sqrt(1+t).
        y=(h+(h*h+4*a.sqrt()*(z+a.sqrt())).sqrt())/(2*a.sqrt())
        t=y*y-1
        return t<1 and e**2+L*(t/(1+(1-t).sqrt()))**2 < dist*dist
    lo=0;hi=90000
    while lo+1<hi:
        mid=(lo+hi)//2
        if condition(mid):lo=mid
        else:hi=mid
    assert lo>0 and condition(lo)
    w=[trunc(-2*H[i,j],2**42)for i,j in combinations(range(21),2)]
    assert A(2)*210/(2**42)<A('3e-10')
    print(name,'projector <=',lo,'/ 10^6 implies displacement <',dist.str(8),'L',L.str(8),'a',a.str(8))
    return {'tag':name,'limit':lo,'linear':w}
out=[]
with lzma.open(tree/'push'/'stationary'/'balls.xz','rt') as f:tests=json.load(f)
assert [c['index']for c in tests]==[k for k in range(36)if k not in [9,14]]
P=table(tree/'local'/'reference.txt')
Z=table(tree/'bridge'/'saddle.txt')
B=table(tree/'push'/'stationary'/'second.txt')
out.append(one(P,A('.17399'),'P'))
out.append(one(Z,A('.1629'),'Z'))
assert A('.1629')**2+A('.05357')**2+2*A('.00251')*A('.1629')<A('.17399')**2
out.append(one(B,A('.14999'),'B'))
for c in tests:
    out.append(one(c['shape'],A(c['r'])/10000-A('.00001'),str(c['index'])))
payload=json.dumps(out,separators=(',',':'))+'\n'
path=here/'cuts.json'
if sys.argv[1:]==['--generate']:path.write_text(payload)
else:assert path.read_text()==payload
print('PASS: 37 rational projector tests')
