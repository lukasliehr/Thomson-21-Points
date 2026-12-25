"""Integer proof on all signed parameters for a chord lying behind a hull chord."""

N = 10**6
b = 791500
low = 440000
dmax = 343000


def check():
    assert 2 * 720000 * N > b * (N + 720000)
    assert (b - 720000) * N < dmax * (N - b)
    assert 560000 * N * N < (N - 365000) * (N * N - dmax * dmax)
    assert 560000 * (b - 738500) ** 2 < 37000 * (N - b) ** 2
    # The forbidden triple strengthens the near-end estimate.
    assert 2 * 260000 < N - 477000
    assert 260000 * 120000 * 160 > (N + dmax) * N
    assert 66000 * N < 214000 * 308412
    assert 560000 * N * N < (N - 381100) * (N * N - 308412**2)
    assert 560000 * (786000 - 735600) ** 2 < 31200 * 214000**2


def exclude(box, cut):
    a0, a1, d0, d1, x0, x1 = box
    ma = max(0, a0, -a1)
    md = max(0, d0, -d1)
    if ma > max(-d0, d1):
        return True
    # Lower bound P0*N with P0=.72+.28*a*a
    P = 720000 + 280000 * ma * ma // (N * N)
    if (P + md) * N >= b * (N + md):
        return True

    # End-point minima for (P+t)/(1+t).
    def F(t):
        return 2 * (P + t) * N // (N + t)

    def G(t):
        return 1440000 + 560000 * t // N

    # Four row/column constraints; x is the side opposite the small side.
    # (1+z)u >= A-(1-z)r and (1-y)u >= B-(1+y)x.
    # Each fractional linear expression is minimized at an endpoint.
    def other(A, B, z0, z1, y0, y1):
        return max(
            min((A * N - (N - z) * cut) // (N + z) for z in (z0, z1)),
            min((B * N - (N + y) * x1) // (N - y) for y in (y0, y1)),
        )

    u = other(G(-a1), F(d0), d0, d1, a0, a1)
    v = other(F(-d1), G(a0), a0, a1, d0, d1)
    if max(u, v) >= b:
        return True
    xlo = max(
        x0,
        min((G(a0) * N - (N - d) * b) // (N + d) for d in (d0, d1)),
        min((F(d0) * N - (N - a) * b) // (N + a) for a in (a0, a1)),
    )
    if xlo > x1:
        return True
    return 1000 * sum(max(0, w - low) ** 12 for w in (u, v, xlo)) > 2081 * (b - low) ** 12


def prove(cut=440000):
    stack = [(-dmax, dmax, -dmax, dmax, -N, b)]
    count = 0
    while stack:
        box = stack.pop()
        if exclude(box, cut):
            count += 1
            continue
        _, k = max(((box[i + 1] - box[i]) * (2 if i == 2 else 1), i) for i in [0, 2, 4])
        l, h = box[k : k + 2]
        m = (l + h) // 2
        assert l < m < h, box
        stack.extend([box[:k] + q + box[k + 2 :] for q in [(l, m), (m, h)]])
    print("PASS all four sides exceed", cut, "integer terminal boxes", count)


def rings():
    from tasks import C, S, rec, orbits, pairs
    from itertools import combinations

    poles = {12, 13, 14, 15}
    fixed = C - set(S)
    assert len(fixed) == 28
    assert not any(poles.intersection(e) for e in fixed)
    support = C | set().union(*map(set, orbits[9:12]))

    def adj(E, v):
        return {u for e in E if v in e for u in e if v != u}

    assert len(support) == 62
    for (j, i), r in rec.items():
        assert {e for e, (l, h) in zip(pairs, r["intervals"], strict=True) if h > low} <= support
    triangles = [t for t in combinations(range(21), 3) if set(combinations(t, 2)) <= fixed]
    assert len(triangles) == 4
    for p in sorted(poles):
        ring = adj(C, p)
        assert len(ring) == 6 and ring == adj(support, p)
        order = [min(ring)]
        for k in range(5):
            v = order[-1]
            assert len(adj(fixed, v) & ring) == 2
            order.append(min((adj(fixed, v) & ring) - set(order)))
        assert set(order) == ring and order[-1] in adj(fixed, order[0])
        for k, v in enumerate(order):
            assert adj(support, p) & adj(support, v) == {order[k - 1], order[(k + 1) % 6]}
            assert tuple(sorted((order[k - 1], order[(k + 1) % 6]))) not in support
        print("PASS six-cycle of fixed edges about", p, order)
    print("PASS outer subdivision, 4 triangles, 4 hexagons and 5 quadrilaterals")


if __name__ == "__main__":
    check()
    prove(443000)
    rings()
