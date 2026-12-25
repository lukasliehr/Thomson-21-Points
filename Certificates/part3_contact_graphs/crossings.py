"""Step 3.8. Bounds for the six products of a crossing, with integers.

Two contacts cross. Let u >= v >= .44 be their products and let the four sides of the quadrilateral be contacts.
By step 1.10 the sum of w(t) = ((t - .44)/.3515)^12 over all contacts is below 2.081. The four sides and the two
diagonals of the crossing need a part of this budget, and the part is larger if one of the sides is smaller.
The estimates are in AnalyticArguments/part3_contact_graphs.md, "Crossings"."""
from math import isqrt

if not __debug__:
    raise RuntimeError('Assertions required')
N = 10**7                 # products are integers divided by N
A = 4_400_000             # .44
B = 7_915_000             # .7915
P = 7_200_000             # .72 = (1 + .44) / 2
L = 2_200_000             # .22
D = 4 * N * N

# The results in millionths. labels.py uses them.
ONE = dict(retained=659054, omitted=545743, side=464900)                 # one crossing
TWO = dict(retained=655751, omitted=544190, side=469500, common=563600)  # two crossings with a common side


def ceilroot(v):
    """The smallest integer y with y^11 >= v."""
    assert v >= 0
    if not v:
        return 0
    y = 1 << ((v.bit_length() + 10) // 11)
    while True:
        t = (10 * y + v // y**10) // 11
        if t >= y:
            break
        y = t
    y += int(y**11 < v)
    assert (y - 1)**11 < v <= y**11
    return y


def required(side, price):
    """Shows: if one side has a product at most side/N, the other three sides need more than price millionths
    of the budget. Returns the number of boxes of the subdivision."""
    assert A <= side <= B and price > 0

    def visit(l, h, a, b):
        # m in [l,h]/N and z in [a,b]/N describe the position of the crossing. All weights are scaled by D.
        least = max(0, l, -h)**2
        lower = 4 * (P * N * N + (N - P) * least + L * N * a)  # lower bound for the product H
        if lower > B * D:
            return 1
        alpha, opposite = (N + h)**2 - N * a, (N - l)**2 - N * a
        if min(alpha, opposite) < 0:
            return 1
        # Jensen's inequality for the two weights with mixed signs.
        e = N * N - least + N * b
        mixed = (2 * e)**10 * (2 * (e * e + 4 * N**3 * b))
        denominator = (ceilroot(mixed) + ceilroot(opposite**12))**11
        need = lower - A * D - alpha * (side - A)
        if need > 0 and 10**6 * need**12 > price * (B - A)**12 * denominator:
            return 1
        if h - l > b - a:
            mid = (l + h) // 2
            assert l < mid < h
            return visit(l, mid, a, b) + visit(mid, h, a, b)
        mid = (a + b) // 2
        assert a < mid < b
        return visit(l, h, a, mid) + visit(l, h, mid, b)

    return visit(-5_100_000, 5_100_000, 0, N)


def diagonals(u, v, price):
    """Shows: diagonals with products at least u and v need more than price millionths, with the four sides."""
    y = isqrt((N + u) * (N + v) * N * N) // 2  # below sqrt((1+u)(1+v))/2, in units of 1/N^2
    assert y > A * N and A <= v <= u <= B
    assert 10**6 * (4 * (y - A * N)**12 + (N * (u - A))**12 + (N * (v - A))**12) > price * (N * (B - A))**12


def main():
    # Constants of the lower bound H >= J + .22 z for |m| < .51.
    assert 2 * P == N + A and 0 < L < N - P
    assert P * 10000 + (N - P) * 51**2 > B * 10000
    assert (N - P) * (P * 10000 - (N - P) * 51**2) > L * (P * 10000 + (N - P) * 51**2)
    boxes = required(4_649_000, 2_081_000)
    # Two crossings with a common side: the three other sides of one need .0575, this leaves 2.0235 for the other.
    # If the common side were at most .5636, both triples of other sides would need more than half of the budget.
    assert 2_081_000 - 57_500 == 2_023_500 and 2 * 1_040_500 == 2_081_000
    boxes += required(B, 57_500) + required(4_695_000, 2_023_500) + required(5_636_000, 1_040_500)
    for retained, omitted, price in [(6_590_540, 5_457_430, 2_081_000), (6_557_510, 5_441_900, 2_023_500)]:
        diagonals(retained, A, price)
        diagonals(omitted, omitted, price)
    print('PASS bounds for the products at crossings,', boxes, 'boxes')


if __name__ == '__main__':
    main()
