"""Marked triangles from crossing quadrilaterals, with exact rational checks."""
from pathlib import Path
import json,sys
from verify import Face, Q, X, Y, Z, test_box, display
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
a=Q(44,100)
b=Q(7915,10000)
c=Q(1336,10000)
t=Q(307,1000)
lam=Q(823,1000)
p=(1+a)/2
h=t*t
U=Q(167641622410,10**9)

def geometry():
    assert 0<t<1 and 0<c and p>b*b and b>=p
    assert p*(p+(1-p)*t)**2>b*b*(p+(1-p)*h)
    assert (1-p)**2-2*c*p<0
    assert p*(1-p)-2*c*p+((1-p)**2-2*c*p)*h/2-2*c*c*h*(1+h/2)**2>0
    assert 0<lam<=(1-h)*p/b

def check(path,exe,micros):
    face=Face(path)
    assert not face.factors and face.n==21 and face.box==[(Q(-1),a),(a,b)]
    data=json.loads(Path(path).read_text())
    mu,debit=(Q(data[key],2**data['scale']) for key in ('mu','debit'))
    assert mu>=0 and debit>0
    tests=list(micros) if isinstance(micros,(tuple,list)) else [micros]*5
    assert len(tests)==5 and min(tests)>=0
    loss=[]
    for j in range(5):
        P,D=face.polynomial(min(j,3))
        if j==4:
            u,v,w=[a+(b-a)*r for r in (X,Y,Z)]
            def g(x):
                return x-p+(x-p)**2/(4*c)
            P-=debit+mu*(g(v)+g(w)-lam*(u-a))
        allowance=Q(tests[j],10**6)
        price,nodes=test_box([j],P+allowance,D,exe)
        loss.append(price+allowance)
        print('  subdivisions',nodes,'loss',loss[-1],flush=True)
    l0,l1,l2,l3,l4=loss
    M,T,W,F=face.linear
    M+=19*(l1-l0)
    T+=-l0+3*l1-3*l2+l3
    W+=l0-2*l1+l2
    raw=face.C*(face.c-l0)-21*sum(face.Z)
    count_factors=(M+2*T+10*W,T,W,4*(l4-l3-debit),raw-U-F+76*T+315*W)
    norm=max(map(abs,count_factors[:-1]))
    assert norm>0
    print("verified: %g m %+g H %+g V %+g q >= %.9f" % tuple(display(z/norm) for z in count_factors),flush=True)
    return count_factors

def feasible(cut, m, H, V, q):
    M,t,w,k,rhs=cut
    return M*m+t*H+w*V+k*q>=rhs

if __name__=='__main__':
    geometry()
    check(Path(sys.argv[1]), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
