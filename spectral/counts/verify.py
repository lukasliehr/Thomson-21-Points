"""Exact affine count checks for spherical Thomson configurations.
Adapted from N16/Certificates/Reference/smaller/bounds/check_faces.py.
Arguments: ./bern certificate.json [certificate.json ...]. No SDP code needed.
"""
from pathlib import Path
import math,sys,json
sys.path.insert(0,str(Path(__file__).parent/'ref'))
from check_cross import eval_cheb
from check_stats import X,Y,Z,one,Q,leg,cheb,test_box
import check_faces
from fractions import Fraction
def display(x):return int(x.numerator)/int(x.denominator)
def rat(s):
    v=Fraction(s)
    return Q(v.numerator,v.denominator)
class Face(check_faces.Face):
    def __init__(self,path):
        data=json.loads(Path(path).read_text())
        self.n=data["n"]
        self.dmax=data.get('dmax',6)
        assert self.dmax in (5,6)
        assert self.n in (16,17,18,21)
        self.C=math.comb(self.n,3)
        a,b=rat(data['theta']),rat(data['cap'])
        assert -1<a<b<1
        self.box=check_faces.BOX=[(Q(-1),a),(rat(data.get('edge_min',data['theta'])),b)]
        super().__init__(path)
        assert len(self.U)==len(self.st)==2
    def polynomial(self, j):
        a, b, c, d = self.linear
        P = (
            -self.c
            + a * Q(j, self.n-2)
            + b * int(j == 3)
            + c * (j * (j - 1) // 2)
            + d * Q(1, self.C)
        )
        slots = []
        coords = []
        for i, x in enumerate((X, Y, Z)):
            edge = int(i >= 3 - j)
            lo, hi = self.box[edge]
            t = lo + (hi - lo) * x
            y = 2 * x - 1
            coords.append(y)
            u = (t, edge, cheb(y, 12))
            slots.append(u)
            h, q, ep, er = self.U[edge]
            A = eval_cheb(y, h) - ep - 2 * self.kernel(u, u, one)
            A -= 2 * sum(z * p for z, p in zip(self.Z, leg(t, len(self.Z))[1:]))
            P += A * Q(1, self.n-2)
            others = j - edge
            weights = {
                "min": Q(2 * (edge - 4), self.n-2) + others,
                "max": Q(2 * (self.dmax - edge), self.n-2) - others,
                "common": Q(2, self.n-2) - int(others == 2),
            }
            for name, mult in weights.items():
                F = self.factors.get(str(edge) + name)
                if F is None:
                    continue
                V = u[2][: len(F)]
                P -= mult * sum(
                    v * sum(w * c for w, c in zip(V, row)) for v, row in zip(V, F)
                )
        for i in range(3):
            h = (i + 1) % 3
            w = slots[(i + 2) % 3][0]
            P -= 2 * self.kernel(slots[i], slots[h], w)
            for x, y in ((i, h), (h, i)):
                st = self.st[slots[x][1]]
                _, q, _, er = self.U[slots[y][1]]
                P += (
                    (w - slots[i][0] * slots[h][0])
                    * eval_cheb(coords[x], st)
                    * eval_cheb(coords[y], q)
                )
                P -= sum(map(abs, st)) * er
        u, v, w = [x[0] for x in slots]
        return P, 1 + 2 * u * v * w - u * u - v * v - w * w
    def checked(self,exe,preloss=Q(0),weighted=False):
        allowances=preloss if isinstance(preloss,list) else [preloss]*4
        assert len(allowances)==4 and min(allowances)>=0
        raw=self.C*self.c-self.n*sum(self.Z)
        losses=[]
        for j in range(4):
            P,D=self.polynomial(j)
            v,n=test_box([j],P+allowances[j],D,exe)
            print("  subdivisions",n,"per-triple loss",v,flush=True)
            losses.append(v+allowances[j])
        a,b,c,d=self.linear
        if weighted:
            # The four multiplicities are C-(n-2)m+W-T, (n-2)m-2W+3T, W-3T and T.
            l0,l1,l2,l3=losses
            a+=(self.n-2)*(l1-l0)
            b+=-l0+3*l1-3*l2+l3
            c+=l0-2*l1+l2
            loss=l0
        else:
            loss=max(losses)
        B=raw-self.C*loss
        # E + (a+2b+10c)m + b H + c V + d - (4n-8)b - 15n c >= B
        U=Q({16:92911655303,17:106050404829,18:120084467448}[self.n],10**9)
        cm=a+2*b+10*c
        rhs=B-U-d+(4*self.n-8)*b+15*self.n*c
        print("raw",display(raw),"constant loss",display(self.C*loss),"weighted",weighted,"bound",B)
        alpha=max(abs(cm),abs(b),abs(c))
        assert alpha>0
        print("checked: %g m %+g H %+g V >= %.9f" % tuple(display(t/alpha) for t in (cm,b,c,rhs)), flush=True)
        return cm,b,c,rhs
def verify():
    exe=Path(sys.argv[1]).resolve()
    limits=None
    for path in sys.argv[2:]:
        face=Face(path)
        key=(face.n,face.box)
        if limits is None:
            limits=key
            n=face.n
            opts=[(h,m,d) for m in range(2*n,3*n-5) for h in range(3*n-5-m)
                  for d in range(n+1) if 0<=2*m-5*n+d<=n-d]
        assert limits==key
        print(path,key,"local assumptions",sorted(face.factors),"dmax if max factors present",face.dmax,flush=True)
        p,q,r,s=face.checked(exe)
        opts=[(h,m,d) for h,m,d in opts if p*m+q*h+r*d>=s]
        print("surviving parameter triples",len(opts))
    if limits is not None:
        print("Combined in degrees 4..6 and a triangulation with edges removed, under all hypotheses")
        for h,m in sorted(set((h,m) for h,m,d in opts)):
            ds=[d for y,x,d in opts if (y,x)==(h,m)]
            print(f"H={h} m={m} n4={min(ds)}..{max(ds)}")
if __name__=="__main__":verify()
