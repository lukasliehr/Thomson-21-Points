"""The common radial reconstruction. The input labels are those of exact graph 14."""
from pathlib import Path
import sys,json,itertools
from flint import arb as A,ctx
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
chart=json.loads((here/'chart.json').read_text())
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def cross(a,b):return [a[i-2]*b[i-1]-a[i-1]*b[i-2]for i in range(3)]
def norm(x):return [u/dot(x,x).sqrt()for u in x]
def reconstruct(vals):
    """Exact formula with Arb enclosures. Wide boxes may require splitting first."""
    assert len(vals)==39
    v=iter(vals)
    i,j,k=chart['root'];t=next(v)
    X=[None]*21
    X[i]=[A(1),A(0),A(0)];X[j]=[t,(1-t*t).sqrt(),A(0)]
    for _,a,b,c in [[0,i,j,k]]+chart['steps']:
        x,y=X[a],X[b];t=dot(x,y);p,q=next(v),next(v)
        den=1-t*t
        det=1+2*t*p*q-t*t-p*p-q*q
        assert den>0 and det>0 and X[c]is None
        X[c]=[((p-t*q)*u+(q-t*p)*w+det.sqrt()*z)/den for u,w,z in zip(x,y,cross(x,y))]
    assert all(x is not None for x in X)
    return X
if __name__=='__main__':
    ctx.prec=448
    frontier=json.loads((here/'frontier.json').read_text())
    rows=[norm([A(int(x))for x in r.split()]) for r in (here.parents[1]/'local/reference.txt').read_text().splitlines()]
    X=[None]*21
    for i,j in enumerate(frontier['reference_to_record']):X[j]=rows[i]
    Y=reconstruct([dot(X[i],X[j])for i,j in chart['coordinates']])
    for i,j in itertools.combinations_with_replacement(range(21),2):
        assert abs(dot(X[i],X[j])-dot(Y[i],Y[j]))<A('1e-95')
    for i,j,k in chart['oriented_faces']:assert dot(cross(Y[i],Y[j]),Y[k])>0
    print('PASS 39 inputs recover the candidate table to 1e-95 in each Gram entry, with all shared orientations.')
