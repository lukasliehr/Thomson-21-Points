"""Directed bounds on marked quadrilaterals using only integer arithmetic."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 10**7
A = 4_400_000
B = 7_915_000
P = 7_200_000
L = 2_200_000
D = 4*N*N


def ceilroot(v):
    assert v >= 0
    if not v:
        return 0
    y = 1 << ((v.bit_length() + 10) // 11)
    while True:
        t = (10*y + v // y**10) // 11
        if t >= y:
            break
        y = t
    y += int(y**11 < v)
    assert (y-1)**11 < v <= y**11
    return y


def required(side, price):
    # Side products are in units of 1/N. The twelfth-power budget uses millionths.
    assert A <= side <= B and price >= 0

    def visit(l, h, a, b):
        # m in [l,h]/N, z in [a,b]/N. Weights are scaled by D.
        least = max(0, l, -h)**2
        lower = 4*(P*N*N + (N-P)*least + L*N*a)
        if lower > B*D:
            return 1
        alpha = (N+h)**2 - N*a
        opposite = (N-l)**2 - N*a
        if min(alpha, opposite) < 0:
            return 1

        # Apply Jensen to the two mixed-sign weights.
        e = N*N - least + N*b
        mixed = (2*e)**10 * (2*(e*e + 4*N**3*b))
        denominator = (ceilroot(mixed) + ceilroot(opposite**12))**11
        if price == 0:
            den = (ceilroot(2*alpha**12) + ceilroot(mixed) + ceilroot(opposite**12))**11
            width = (B-A)*N*N
            gain = 1_560_000 * (least + N*a)
            if 1000*((width+gain)*D)**12 > 3318*width**12*den:
                return 1
        else:
            need = lower - A*D - alpha*(side-A)
            if need > 0 and 10**6*need**12 > price*(B-A)**12*denominator:
                return 1
        if h-l > b-a:
            mid = (l+h)//2
            assert l < mid < h
            return visit(l, mid, a, b) + visit(mid, h, a, b)
        mid = (a+b)//2
        assert a < mid < b
        return visit(l, h, a, mid) + visit(l, h, mid, b)

    return visit(-5_100_000, 5_100_000, 0, N)


def check_diagonal(u, v, price):
    # A rational lower bound on sqrt((1+u)(1+v))/2, at N^2 scale.
    y = isqrt((N+u)*(N+v)*N*N)//2
    assert y > A*N and A <= v <= u <= B
    assert 10**6 * (4*(y-A*N)**12 + (N*(u-A))**12 + (N*(v-A))**12) > price*(N*(B-A))**12


def check():
    assert 2*P == N+A
    assert P*10000 + (N-P)*51**2 > B*10000
    assert (N-P)*(P*10000 - (N-P)*51**2) > L*(P*10000 + (N-P)*51**2)
    assert 0 < L < N-P
    for side, price in [(4_649_000, 2_081_000), (4_695_000, 2_023_500),
                        (5_636_000, 1_040_500), (B, 57_500)]:
        print("PASS side", side, "price", price, "boxes", required(side, price))
    assert 2_081_000 - 57_500 == 2_023_500 and 2*1_040_500 == 2_081_000
    for cap, other, price in [(6_590_540, 5_457_430, 2_081_000), (6_557_510, 5_441_900, 2_023_500)]:
        check_diagonal(cap, A, price)
        check_diagonal(other, other, price)
        print("PASS strict diagonal caps", cap, other, "price", price)


    # For p,q in [.72,.828] the minimum coefficients of x^2 and y^2
    # in H^2-pq are .72*.172. Also H+sqrt(pq) is less than 2b.
    assert 2*8_280_000 > N + 6_557_510
    assert P*1_720_000 > B*1_560_000
    radius = 7_591_250
    assert 2*3318*(radius-A)**12 > 2081*(B-A)**12
    assert 4*radius**2 < (N+6_007_600)*(N+A)
    print("PASS half-price comparison, boxes", required(B, 0))

if __name__ == "__main__":
    check()
