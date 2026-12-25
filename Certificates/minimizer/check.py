"""Step 5.2. The minimizer X_*: symmetries, convex hull, coordinates and energy.

    python3 check.py            verifies minimizer.json
    python3 check.py --write    writes it

Input from step 5.1 (AnalyticArguments/part5_balls.md, Section 3): after an orthogonal map X_* is within 1e-99 of the
table P, reference.txt with normalized rows, E(P) - 1e-200 <= E(X_*) <= E(P), and a relabelling that preserves the products of
P up to 1e-97 preserves those of X_*. All statements are proved in ball arithmetic for every table within 1e-99 of P.

minimizer.json
    points         coordinates of X_* with 95 decimals. The third axis is the point 17, the coordinate planes are the mirrors
    energy_floor   a number with 100 decimals. E(X_*) lies between it and it + 1e-100
    symmetries     the four relabellings, and the signs of the corresponding diagonal matrices
    orbits, edges, faces   orbits of the points, the 57 edges and 38 triangles of the convex hull"""
import json
import sys
from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, ctx

if not __debug__:
    raise RuntimeError('Assertions required')
ctx.prec = 520
here = Path(__file__).resolve().parent
N, DIGITS = 21, 95
pairs = list(combinations(range(N), 2))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def det(a, b, c):
    return arb_mat([a, b, c]).det()


def unit(v):
    s = dot(v, v).sqrt()
    return [a / s for a in v]


def automorphisms(neighbours):
    out = []

    def walk(p):
        i = len(p)
        if i == N:
            out.append(tuple(p))
        for j in range(N):
            if i < N and j not in p and all((k in neighbours[i]) == (p[k] in neighbours[j]) for k in range(i)):
                walk(p + [j])
    walk([])
    return out


def decimal(x):
    """x rounded to 95 decimals. The coordinates that are zero by symmetry are written as 0."""
    if abs(x) < arb('1e-95'):
        return '0'
    n = int((x.mid() * arb(10)**DIGITS + arb('0.5')).floor().unique_fmpz())
    s = str(abs(n)).rjust(DIGITS + 1, '0')
    return ('-' if n < 0 else '') + s[:-DIGITS] + '.' + s[-DIGITS:]


def main():
    P = [unit([arb(int(v)) for v in row.split()]) for row in (here / 'reference.txt').read_text().splitlines()]
    assert len(P) == N and all(len(r) == 3 for r in P)
    X = [[a + arb(0, '1e-99') for a in r] for r in P]
    products = {(i, j): dot(X[i], X[j]) for i, j in pairs}
    cut = arb('0.44')
    assert all(t > cut or t < cut for t in products.values())
    edges = [e for e in pairs if products[e] > cut]
    neighbours = [{j for j in range(N) if (min(i, j), max(i, j)) in edges} for i in range(N)]
    faces = [t for t in combinations(range(N), 3) if all(e in edges for e in combinations(t, 2))]
    assert len(edges) == 57 and len(faces) == 38

    # Symmetries: the four automorphisms of the graph preserve all products up to 1e-97.
    group = automorphisms(neighbours)
    assert len(group) == 4 and all(p[17] == 17 and all(p[p[i]] == i for i in range(N)) for p in group)
    for p in group:
        assert all(abs(dot(X[p[i]], X[p[j]]) - products[i, j]) < arb('1e-97') for i, j in pairs)
    basis = next(t for t in combinations(range(N), 3) if abs(det(*[X[i] for i in t])) > arb('0.5'))
    proper = {p: (det(*[X[p[i]] for i in basis]) * det(*[X[i] for i in basis])) > 0 for p in group}
    mirrors = sorted(p for p in group if not proper[p])
    turn, = [p for p in group if proper[p] and p != tuple(range(N))]
    assert len(mirrors) == 2

    # Coordinates: the axes are the normals of the mirrors, oriented by the first moved point, and the point 17.
    axes = []
    for p in mirrors:
        i = min(i for i in range(N) if p[i] != i)
        axes.append(unit([a - b for a, b in zip(X[i], X[p[i]])]))
    axes.append(X[17])
    assert all(abs(dot(a, b)) < arb('1e-96') for a, b in combinations(axes, 2))
    C = [[dot(r, e) for e in axes] for r in X]
    signs = {tuple(range(N)): (1, 1, 1), mirrors[0]: (-1, 1, 1), mirrors[1]: (1, -1, 1), turn: (-1, -1, 1)}
    assert all(abs(C[p[i]][k] - s[k] * C[i][k]) < arb('1e-95') for p, s in signs.items() for i in range(N) for k in range(3))

    # The convex hull: the plane of each triangle has all other points on one side. 21 - 57 + 38 = 2, so there are no more faces.
    for t in faces:
        side = [det(*[[x - y for x, y in zip(C[q], C[t[0]])] for q in (t[1], t[2], i)]) for i in range(N) if i not in t]
        assert all(v > 0 for v in side) or all(v < 0 for v in side)
    assert all(sum(set(e) <= set(t) for t in faces) == 2 for e in edges)

    # The energy, in units of 1e-100.
    energy = sum(1 / (2 - 2 * dot(P[i], P[j])).sqrt() for i, j in pairs) * arb(10)**100
    floor = int((energy - arb('1e-90')).floor().unique_fmpz())
    assert arb(floor) < energy - arb('1e-90') and energy < arb(floor + 1)

    data = dict(points=[['1' if (i, k) == (17, 2) else decimal(C[i][k]) for k in range(3)] for i in range(N)], digits=DIGITS,
                energy_floor=str(floor)[:-100] + '.' + str(floor)[-100:],
                symmetries=[dict(permutation=list(p), signs=list(s)) for p, s in signs.items()],
                orbits=[list(o) for o in sorted({tuple(sorted({p[i] for p in group})) for i in range(N)})],
                edges=[list(e) for e in edges], faces=[list(t) for t in faces])
    path = here / 'minimizer.json'
    if '--write' in sys.argv:
        rows = ['"%s": %s' % (k, '[\n  ' + ',\n  '.join(map(json.dumps, v)) + '\n]' if k in ('points', 'symmetries') else json.dumps(v))
                for k, v in data.items()]
        path.write_text('{\n' + ',\n'.join(rows) + '\n}\n')
    have = json.loads(path.read_text())
    assert set(have) == set(data) and all(have[k] == data[k] for k in data if k != 'points')
    Y = [[arb(v) for v in r] for r in have['points']]
    assert all(abs(Y[i][k] - C[i][k]) < arb('1e-94') for i in range(N) for k in range(3))
    print(f'PASS {data["energy_floor"][:24]}... < E(X_*), known to 100 decimals. Symmetry group of order 4 with orbits of sizes '
          f'{sorted(map(len, data["orbits"]))}, hull with 57 edges and 38 triangles')
    print('smallest product of an edge %.9f, largest other product %.9f' % (
        min(float(products[e].mid()) for e in edges), max(float(products[e].mid()) for e in pairs if e not in edges)))


if __name__ == '__main__':
    main()
