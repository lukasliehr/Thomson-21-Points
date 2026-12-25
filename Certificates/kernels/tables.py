"""Tables of directed nodal values for the family inequality and for the leaves of the kinds L and H.

    python3 tables.py N M [--all-faces]        writes tabN-M.bin, bdN.bin, extraN.bin into the current folder

N nodes for the products on the edges, M nodes for every other type of pair. A product interval is divided
into cells, .44 is a node of both sides. The tables contain lower values at the nodes and bounds for the
interpolation error on the cells, everything in units of 2^-28. The estimates are in
AnalyticArguments/part2_enumeration.md, "Tables". All decisions use integers, rationals or balls (python-flint).

--all-faces uses the condition G - .806^2 J >= 0 also on faces of three contacts. The leaves of the kinds
L and H need this form, the comparisons of Part 2 use it only on faces with a weak edge."""
import itertools
import math
import sys
from fractions import Fraction as Q

import numpy as np
from flint import arb, ctx

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and a little-endian machine required')
ctx.prec = 96
P = 1 << 28
LO, CUT, HI, HH = Q(299, 1000), Q(44, 100), Q(792, 1000), Q(806, 1000)**2
EDGE = 18


def a(x):
    return arb(x.numerator) / x.denominator


def floor(x):
    y = x * P
    k = int(y.lower().floor().unique_fmpz())
    assert k <= y and y <= k + 2 and abs(k) <= 4 * P
    return k


def upper(x):
    y = x * P
    k = int(y.upper().ceil().unique_fmpz())
    assert k >= y and abs(k) <= 4 * P
    return k


def intervals(m, c):
    """The nodes of the type c as (t, step, tag). The types are those of graph.hpp: 0 to 8 is the number of
    common neighbours of a pair that is opposite to no edge, 9 + that number if it is opposite to an edge
    (1 if a common neighbour is isolated), 18 an edge. The ranges are step 1.10 of the proof. The tag is 1
    for a weak edge, and for a contact that is no edge."""
    if c == EDGE:
        lo, hi = LO, HI
    else:
        k = c % 9
        lo = 2 * k * LO * LO / (1 + (k - 1) * HI) - 1
        hi = Q(20 if c == 0 else 398 if c == 1 else 351 if c == 2 else 325 if c < 9 else 546, 1000)
    if lo < CUT < hi:
        left = m // 3 - 1 if c == EDGE else 3 * m // 4 - 1
        right = m - left - 2
        weak, contact = (1, 0) if c == EDGE else (0, 1)
        return ([(lo + (CUT - lo) * i / left, (CUT - lo) / left, weak) for i in range(left + 1)]
                + [(CUT + (hi - CUT) * i / right, (hi - CUT) / right, contact) for i in range(right + 1)])
    return [(lo + (hi - lo) * i / (m - 1), (hi - lo) / (m - 1), 0) for i in range(m)]


def radials(c, m):
    """f, P_1, ..., P_6, -sqrt(2-2t), -sqrt(2+2t) at the nodes, and their interpolation losses for a
    positive and for a negative coefficient."""
    points = intervals(m, c)
    rows = []
    for i, (u, step, tag) in enumerate(points):
        t = a(u)
        f = 1 / (2 - 2 * t).sqrt()
        polys, pr, sec = [arb(1), t], [arb(0), arb(1)], [arb(0), arb(0)]  # P_j, P_j', P_j''
        for j in range(1, 6):
            sec.append(((2 * j + 1) * (2 * pr[-1] + t * sec[-1]) - j * sec[-2]) / (j + 1))
            pr.append(((2 * j + 1) * (polys[-1] + t * pr[-1]) - j * pr[-2]) / (j + 1))
            polys.append(((2 * j + 1) * t * polys[-1] - j * polys[-2]) / (j + 1))
        v = [floor(x) for x in [f] + polys[1:] + [-((2 - 2 * t).sqrt()), -((2 + 2 * t).sqrt())]]
        lo, hi = points[max(0, i - 1)][0], points[min(i + 1, m - 1)][0]
        assert hi - u <= step and u - lo <= step
        x, z, h = a(lo), a(hi), a(step)
        # The two square roots occur only for pairs that are opposite to an edge.
        norm = ([1 / (2 - 2 * z) / (2 - 2 * z).sqrt(), 1 / (2 + 2 * x) / (2 + 2 * x).sqrt()]
                if c == 1 or 11 <= c < 18 else [arb(0), arb(0)])
        f2 = 3 / (2 - 2 * z)**2 / (2 - 2 * z).sqrt()
        w = h * h / 8
        delta = [0, 0, 15, 105, 420, 1260]  # bounds for |P_j'''| on [-1,1]
        pos = [upper(w * f2)] + [upper(w * (y + h * d)) for y, d in zip(sec[1:], delta)] + [upper(w * n) for n in norm]
        neg = [0] + [upper(w * (-y + h * d)) for y, d in zip(sec[1:], delta)] + [0, 0]
        rows.append(v + pos + neg + [floor(t - a(Q(65, 100))), tag])
    return np.array(rows, dtype='i4')


def root_floor(x):
    return Q(math.isqrt(x * 10**12 // 1), 10**6)


def slab_bounds(box):
    """Upper bounds for the interpolation errors of the angle and of A, B, C on a cell of the face table, or
    None if no face of the triangulation has its products in the cell."""
    lo, hi = zip(*box)
    step = max(y - x for x, y in box)
    # A face with a weak edge has Gram matrix >= .806^2 times the all-ones matrix. An upper bound below
    # zero for the shifted determinant excludes the whole cell.
    weak = sum(y <= CUT for y in hi)
    if weak == 3:
        return None
    if weak:
        V = [(x - HH, y - HH) for x, y in box]
        h = 1 - HH
        dmax = h**3 + 2 * max(w * p * q for w, p, q in itertools.product(*V)) - h * sum(max(0, x, -y)**2 for x, y in V)
        if dmax < 0:
            return None
    d = min(1 + 2 * x * y * z - x * x - y * y - z * z for x, y, z in itertools.product(*box))
    assert d > 0
    l, b = min(lo), max(hi)
    r, f = max(b - l * l, b * b - l), 1 - b * b
    t, g = root_floor(d), root_floor(f)
    assert t > 0 and g > 0
    angle = r / (d * t) + 2 * ((b / f + 2 * b * r / f**2) / t + r * r / (f * d * t))
    axial = 3 * (2 * b) / (2 + 2 * l)**2 / root_floor(2 + 2 * l)
    trans = 3 * (b - l) / (2 - 2 * b)**2 / root_floor(2 - 2 * b)
    height = (2 * (1 - l * l) / (d * t) + (1 - l * l)**2 / (d * t * g) + 2 * b * r / (t * f * g)
              + (1 + 2 * b * b) / (f**2 * g))
    return [math.ceil(P * step**2 * k / 8) for k in [angle, axial, trans, height]]


def faces(n):
    v = [x[0] for x in intervals(n, EDGE)]
    slab = [i for i in range(n - 1) if v[i] < v[i + 1]]
    err = np.full((n, n, n, 4), -1, dtype=np.int32)  # -1: the node belongs to no possible cell
    for inds in itertools.combinations_with_replacement(slab, 3):
        q = slab_bounds([(v[i], v[i + 1]) for i in inds])
        if q is None:
            continue
        assert min(q) >= 0 and max(q) < 4 * P
        for sl in set(itertools.permutations(inds)):
            ids = tuple(slice(k, k + 2) for k in sl)
            err[ids] = np.maximum(err[ids], q)
    h = [a(x) for x in v]
    t = np.zeros((n, n, n, 4), dtype='i4')
    for i, w in enumerate(h):
        r, s = 1 / (2 + 2 * w).sqrt(), 1 / (2 - 2 * w).sqrt()
        for j, p in enumerate(h):
            for k, q in enumerate(h[:j + 1]):
                A, B = (p + q) * r, (q - p) * s
                C = (1 - A * A - B * B).sqrt()
                angle = ((w - p * q) / ((1 - p * p) * (1 - q * q)).sqrt()).acos()
                u = list(map(floor, [angle, A, B, C]))
                t[i, j, k] = u
                if k != j:
                    u[2] = -u[2] - 2
                    t[i, k, j] = u
    out = np.concatenate([t, t.transpose(2, 0, 1, 3), t.transpose(1, 2, 0, 3), err], axis=3)
    assert abs(out.astype(np.int64)).max() <= 4 * P
    return np.ascontiguousarray(out, dtype=np.int32)


def write_values(n, m):
    assert 8 <= n <= 156 and 32 <= m <= 1024 and n % 2 == 0 and m % 2 == 0
    with open(f'tab{n}-{m}.bin', 'wb') as f:
        np.array([n, m, floor(arb.pi())], dtype='i4').tofile(f)
        for c in range(19):
            radials(c, n if c == EDGE else m).tofile(f)
        faces(n).tofile(f)


def write_boundary(n, all_faces):
    """Which nodes can carry a minimum. A node with a negative shifted determinant d counts only together with
    a neighbour of nonnegative d, on the part of the segment where the linear interpolant of d is >= 0."""
    v = intervals(n, EDGE)
    r = 1 - HH
    h = [x - HH for x, _, _ in v]
    L = math.lcm(r.denominator, *[s.denominator for _, s, _ in v], *[x.denominator for x in h])
    g, s, b = [int(x * L) for x in h], [int(step * L) for _, step, _ in v], int(r * L)
    d = []
    for i, j, k in itertools.product(range(n), repeat=3):
        x, y, z = g[i], g[j], g[k]
        scaled = 4 * (b**3 + 2 * x * y * z - b * (x * x + y * y + z * z)) + b * (s[i]**2 + s[j]**2 + s[k]**2)
        d.append(1 if not all_faces and v[i][2] + v[j][2] + v[k][2] == 0 else scaled)

    def idx(u):
        return u[0] * n * n + u[1] * n + u[2]

    allowed = np.zeros(n**3, dtype=np.int32)
    pairs = {}
    for i, j, k in itertools.product(range(n), repeat=3):
        key = idx([i, j, k])
        if d[key] >= 0:
            allowed[key] = 1
            continue
        near = [[y for y in range(x - 1, x + 2) if 0 <= y < n and v[x][2] == v[y][2]] for x in (i, j, k)]
        for adj in itertools.product(*near):
            z = idx(adj)
            if d[z] < 0:
                continue
            u = (-d[key] * 65536) // (d[z] - d[key])
            if u < 65536:
                pairs[key, z] = u
                allowed[key] = 2
    with open(f'bd{n}.bin', 'wb') as f:
        np.array([n, len(pairs)], dtype=np.int32).tofile(f)
        allowed.tofile(f)
        np.array([(i, j, u) for (i, j), u in pairs.items()], dtype=np.int32).tofile(f)


def write_extra(n):
    """Lower nodal values of R/sqrt(D) at weak edges and of R at contacts, where R = y + z - 1 - x and D is
    the Gram determinant of the face with products x, y, z."""
    v = intervals(n, EDGE)
    L = math.lcm(*[t.denominator for t, h, z in v])
    g = [int(L * t) for t, h, z in v]
    assert all(t * L == u for (t, h, z), u in zip(v, g))

    def det(x, y, z):  # L^3 D
        return L**3 + 2 * x * y * z - L * (x * x + y * y + z * z)

    err = np.zeros(n**3, dtype='i4')
    slab = [i for i in range(n - 1) if g[i] < g[i + 1]]
    for ijk in itertools.combinations_with_replacement(slab, 3):
        i, j, k = ijk
        if not v[i][2]:  # no weak edge: the cost is zero
            break
        x, y, z = g[i], g[j], g[k]
        p, q, c = g[i + 1], g[j + 1], g[k + 1]
        D = min(det(*args) for args in itertools.product((x, p), (y, q), (z, c)))
        assert D > 0
        # For a weak edge R <= q + c - L - x. In each variable |D'| <= 2 J / L^2.
        J = max(L * c - x * y, q * c - L * x)
        R = max(0, q + c - L - x)
        h = (p - x)**2 + (q - y)**2 + (c - z)**2
        # The sum of the pure interpolation errors is at most
        # P h/8 [(2J + R L) sqrt(L)/D^(3/2) + 3 R J^2 sqrt(L)/D^(5/2)].
        num = P * h * ((2 * J + R * L) * D + 3 * R * J * J) * L
        den = 8 * D * D * math.isqrt(L * D)
        loss = -(-num // den)
        assert 0 <= loss < P * 2
        for r, s, t in set(itertools.permutations(ijk)):
            I = (r * n + s) * n + t
            for u in (I, I + n, I + n * n, I + n * n + n):
                for w in (u, u + 1):
                    if err[w] < loss:
                        err[w] = loss
    out = np.zeros((n * n * n, 6), dtype='i4')
    mesh = np.arange(n**3).reshape((n, n, n))
    for i, x in enumerate(g):
        if v[i][2]:
            for j, y in enumerate(g):
                for k, z in enumerate(g[:j + 1]):
                    r, d = y + z - L - x, det(x, y, z)
                    lo = math.isqrt(P**2 * r * r * L // d)
                    lo = lo if r >= 0 else -lo - 1
                    for p, q in [(j, k), (k, j)]:
                        for m, idx in enumerate([mesh[i, p, q], mesh[q, i, p], mesh[p, q, i]]):
                            h = lo - int(err[idx])
                            assert abs(h) < 4 * P
                            out[idx, m] = h
        else:
            for j, y in enumerate(g):
                for k, z in enumerate(g):
                    lo = (y + z - L - x) * P // L
                    assert abs(lo) < 4 * P
                    out[mesh[i, j, k], 3] = lo
                    out[mesh[k, i, j], 4] = lo
                    out[mesh[j, k, i], 5] = lo
    out.tofile(f'extra{n}.bin')


if __name__ == '__main__':
    n, m = map(int, sys.argv[1:3])
    assert sys.argv[3:] in ([], ['--all-faces'])
    write_values(n, m)
    write_boundary(n, bool(sys.argv[3:]))
    write_extra(n)
    print('tables with', n, 'and', m, 'nodes', '(condition on all faces)' if sys.argv[3:] else '', flush=True)
