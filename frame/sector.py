"""Directed bound on the positive part of the hinge support residual."""

from math import isqrt

N = 10**6
b = 791500
limit = 24500


def upper(p0, p1, h0, h1):
    if p0+h0 > 511000:
        return True
    s0 = N+p0+h0
    s1 = min(N+p1+h1, 1511000)
    # Twice N^3 times a lower bound for the positive face determinant.
    lo = 2*N*(N*N-p1*p1) - (N-p0)*s1*s1 - (N+p1)*(2*b-s0)**2
    if lo <= 0:
        return False
    d1 = isqrt(lo // (2*N))
    if not d1:
        return False
    # r bounds the sum of the two products in the other face, in millionths.
    a = (N*N-p0*p0)*(2*N*(N+p1)-s0*s0)
    assert a >= 0
    r = min(N+p0, (p1*s1+isqrt(a)+N)//N)
    hi = 2*N*(N*N-p0*p0) - (N-p1)*r*r
    assert hi > 0
    d2 = 1 + isqrt(hi//(2*N))
    return N*(h1*d2 - (N+p0-r)*d1) < limit*d1*d2


def check():
    stack = [(440000, 511000, 0, 71000)]
    count = 0
    while stack:
        box = stack.pop()
        if upper(*box):
            count += 1
            continue
        k = 0 if box[1]-box[0] > box[3]-box[2] else 2
        l, r = box[k:k+2]
        m = (l+r)//2
        assert l < m < r
        for split in [(l, m), (m, r)]:
            stack.append(box[:k]+split+box[k+2:])
    print("PASS support residual < .0245,", count, "terminal boxes")


if __name__ == "__main__":
    check()
