"""A signed local restriction on the other 11 edges in the pivot's wheel."""

if __package__:
    from . import forces as r
else:
    import forces as r

import json

A = r.A


def check(p, ring, limit, slope):
    X = r.load("bridge/saddle.txt")
    C = set(map(tuple, r.previous["graph"]))
    old = json.loads((r.tree / "joint/chart.json").read_text())
    faces = set(tuple(sorted(f)) for f in old["faces"])
    sides = list(zip(ring, ring[1:] + ring[:1]))
    assert len(set(ring)) == 6 and {x for e in C if p in e for x in e if x != p} == set(ring)
    assert all(r.edge(i, j) in C and tuple(sorted([i, j, p])) in faces for i, j in sides)
    for g in r.previous["permutations"]:
        assert all(tuple(sorted([g[i], g[j], g[p]])) in faces for i, j in sides)
    assert all((r.edge(p, k) in C or r.box[r.edge(p, k)][1] <= 440000) for k in range(21) if k != p)
    assert all(g[p] not in e for g in r.previous["permutations"] for e in old["extra"])
    dot = lambda i, j: r.dot(X[i], X[j])
    s = dot(p, ring[0])
    c = A(slope)
    M = A(limit)
    assert s > M

    def test(t):
        h = c * (s - t)
        P = [t] + [dot(p, i) + h for i in ring[1:]]
        Q = [dot(i, j) - h for i, j in sides]
        dP = [A(1)] + [-c] * 5
        total = grad = A(0)
        for k, q in enumerate(Q):
            j = (k + 1) % 6
            u, v = P[k], P[j]
            assert u > 0 and v > 0 and u < 1 and v < 1 and q > 0 and q < 1
            x, y = u.min(v / q), v.min(u / q)
            D = 1 + 2 * x * y * q - x * x - y * y - q * q
            if not D > 0:
                return None
            H = D.sqrt()
            total += ((q - x * y) / ((1 - x * x) * (1 - y * y)).sqrt()).acos()
            grad += ((y - x * q) * dP[k] / (1 - x * x) + (x - y * q) * dP[j] / (1 - y * y) - c) / H
        return total, grad

    deficit = 2 * A.pi() - test(M)[0]
    assert deficit > 0
    stack = [(A(".44"), M)]
    n = 0
    lo = A(100)
    while stack:
        a, b = stack.pop()
        assert b - a > A("1e-8")
        row = test(a.union(b))
        if row is not None and row[1] > 0:
            d = row[1]
            lo = lo.min(d)
            n += 1
        else:
            m = (a + b) / 2
            stack.extend([(a, m), (m, b)])
    print(
        "PASS pivot",
        ring[0],
        p,
        "cap",
        limit,
        "slope",
        slope,
        "angular deficit",
        deficit.lower().str(7),
        "derivative above",
        lo.lower().str(7),
        "intervals",
        n,
    )


if __name__ == "__main__":
    r.ctx.prec = 192
    check(14, [8, 18, 1, 9, 19, 20], ".629", ".075")
    check(12, [3, 5, 4, 10, 7, 11], ".658", ".057")
