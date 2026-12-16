"""Generate certified piecewise-linear supports from a stationary three-point inequality."""
import json
import math
import sys
from pathlib import Path
from fractions import Fraction as R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'counts'))
from verify import Face, Q, X, Y, Z, eval_cheb, test_box

N = 21
GRID = 1 << 10
UNIT = 1 << 38
REGIMES = {
    'contact43': ('0.43', '0.43', '0.80'),
    'contact44': ('0.44', '0.44', '0.792'),
    'narrow': ('0.35', '0.46', '0.792'),
}
TARGET = Q(167641622400, 10**9)


class Shares(Face):
    def __init__(self, path, regime):
        super().__init__(path)
        assert self.n == N and self.C == 1330 and not any(self.linear) and not self.factors
        self.a, self.nonedge, self.b = map(R, REGIMES[regime])
        self.interval = [(-1,self.nonedge), (self.a,self.b)]
        assert self.box == [(Q(R(x).numerator,R(x).denominator),Q(y.numerator,y.denominator)) for x,y in self.interval]
        print('regime',regime,'intervals',self.interval,flush=True)
        data = json.loads(path.read_text())
        self.unit = 2 ** data['scale']
        self.share = data['shares']
        assert len(self.share) == 2 and all(len(row) == 3 for row in self.share)
        assert all(len(v) == 8 and all(type(x) is int for x in v) for row in self.share for v in row)

    def verify(self, executable):
        self.losses = []
        # This small allowance only affects subdivision time. Deduct it explicitly.
        slack = Q(5, 10**7)
        for j in range(4):
            p, det = self.polynomial(j)
            for i, t in enumerate((X, Y, Z)):
                e = int(i >= 3-j)
                p += eval_cheb(2*t-1, [Q(v, self.unit) for v in self.share[e][j-e]])
            eps, count = test_box([j], p+slack, det, executable)
            self.losses.append(R(int((eps+slack).numerator),int((eps+slack).denominator)))
            print("  edges", j, "subdivisions", count, "loss", eps+slack, flush=True)
        return self.C * self.c - self.n * sum(self.Z) - TARGET

    def pair(self, e, c, d, inv_eta):
        """Return coefficients of p_v(t)/eta - t^2, evaluated at t = u / GRID."""
        counts = [19-d+2*e+c, d-2*e-2*c, c]
        assert min(counts) >= 0
        # Accumulate Chebyshev polynomials on the relevant product interval.
        a, b = self.interval[e]
        x, y = -(a+b)/(b-a), 2/(GRID*(b-a))
        ch = [[R(1)], [x, y]]
        for k in range(2, 8):
            row = [R(0)]*(k+1)
            for i, z in enumerate(ch[-1]):
                row[i] += 2*x*z
                row[i+1] += 2*y*z
            for i, z in enumerate(ch[-2]):
                row[i] -= z
            ch.append(row)
        p = [R(0)]*8
        p[0] = -(inv_eta or 1)*sum(w*self.losses[e+r] for r,w in enumerate(counts))/3
        p[2] = -R(int(bool(inv_eta)), GRID**2)
        for k, basis in enumerate(ch):
            coeff = -sum(m * h[k] for m, h in zip(counts, self.share[e]))
            for i, z in enumerate(basis):
                p[i] += R(coeff*(inv_eta or 1), self.unit)*z
        return p


def lower_support(p, left, right):
    """Prove by integer Bernstein coefficients a linear minorant on each grid cell."""
    D = len(p)-1
    den = math.lcm(*(x.denominator for x in p))
    coeff = [int(x*den)*UNIT for x in p]
    den *= math.factorial(D)
    trans = [[math.comb(k,j)*math.factorial(j)*math.factorial(D-j)
              for j in range(k+1)] for k in range(D+1)]
    values = {}
    for u in range(left, right):
        # q((u+s)/GRID) as a polynomial in s, before dividing by the common denominator
        power = [sum(math.comb(i,j)*coeff[i]*u**(i-j) for i in range(j,D+1))
                 for j in range(D+1)]
        bern = [sum(x*y for x,y in zip(row,power))//den for row in trans]
        adjust = min(v - ((D-k)*bern[0]+k*bern[D]+D-1)//D for k,v in enumerate(bern))
        for i,v in ((u,bern[0]+adjust), (u+1,bern[D]+adjust)):
            values[i] = min(v,values.get(i,v))
    hull = []
    for t,q in values.items():
        while len(hull) >= 2:
            x,y = hull[-2]
            u,v = hull[-1]
            if (v-y)*(t-u) < (q-v)*(u-x):
                break
            hull.pop()
        hull.append((t,q))
    assert len(hull) >= 2 and hull[0][0] == left and hull[-1][0] == right
    return hull


def domain(witness, e, c):
    low, high = witness.interval[e]
    if c:
        low = max(low, 2*c*witness.a**2/(1+(c-1)*witness.b)-1)
    return math.floor(low*GRID), math.ceil(high*GRID)


def write(executable, path, outfile, inv_eta, regime):
    assert type(inv_eta) is int and inv_eta in (0,50,100,200,250)
    witness = Shares(path,regime)
    base = witness.verify(executable)
    q = base * (inv_eta or 1) * UNIT
    base_int = int(q.numerator) // int(q.denominator)
    print("verified base", base, "floor in normalized units", base_int, flush=True)
    total = 0
    with outfile.open('w') as f:
        print(inv_eta, base_int, file=f)
        for v in range(144):
            e, z = divmod(v,72)
            d, c = divmod(z,8)
            d += 6
            if 2*(e+c) > d:
                print(v,0,file=f)
                continue
            hull = lower_support(witness.pair(e,c,d,inv_eta), *domain(witness,e,c))
            total += len(hull)
            if not inv_eta:
                print(v,min(y for _,y in hull),file=f)
                continue
            print(v,len(hull),file=f)
            for u,y in hull: print(u,y,file=f)
    print("PASS. Lower support vertices", total, flush=True)


if __name__ == '__main__':
    write(*(Path(p).resolve() for p in sys.argv[1:4]), int(sys.argv[4]), sys.argv[5])
