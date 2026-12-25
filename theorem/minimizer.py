"""Explicit description of the minimizer X_*: coordinates in a symmetric frame, symmetries, convex hull, energy.

    python3 -B theorem/minimizer.py            verify theorem/minimizer.json
    python3 -B theorem/minimizer.py write      write the file

Input from the local theorem (local/PROOF.md, local/check.py): X_* is within 1e-99 of the row-normalized table local/reference.txt after an orthogonal map,
and E(P) - 1e-200 <= E(X_*) <= E(P) for this table P.  Input from classification/check.py: the four permutations below preserve all products of X_* exactly.
So with F = (e_x, e_y, e_z), e_z = X_17, e_x along X_i - X_m(i) for the first reflection m, e_y likewise for the second one, the coordinates of X_* in this frame are
exactly symmetric.  All statements are checked in ball arithmetic for every table whose entries are within 1e-99 of P."""
import json, sys
from itertools import combinations, product
from pathlib import Path
from flint import arb, arb_mat, ctx
if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 520
here = Path(__file__).resolve().parent; N = 21; DIGITS = 95
rows = [[arb(int(v)) for v in r.split()] for r in (here.parent / "local" / "reference.txt").read_text().splitlines()]
assert len(rows) == N and all(len(r) == 3 for r in rows)
P = [[a / sum(b * b for b in r).sqrt() for a in r] for r in rows]
X = [[a + arb(0, "1e-99") for a in r] for r in P]
dot = lambda u, v: sum(a * b for a, b in zip(u, v))
pairs = list(combinations(range(N), 2)); cut = arb("0.44")
G = {(i, j): dot(X[i], X[j]) for i, j in pairs}; get = lambda i, j: G[min(i, j), max(i, j)]
assert all(g > cut or g < cut for g in G.values())
edges = [e for e in pairs if G[e] > cut]; adj = [{j for j in range(N) if j != i and get(i, j) > cut} for i in range(N)]
faces = [t for t in combinations(range(N), 3) if t[1] in adj[t[0]] and t[2] in adj[t[0]] & adj[t[1]]]
assert len(edges) == 57 and len(faces) == 38


def automorphisms():
    out = []
    def walk(p):
        i = len(p)
        if i == N:
            out.append(tuple(p)); return
        for j in range(N):
            if j not in p and len(adj[j]) == len(adj[i]) and all((k in adj[i]) == (p[k] in adj[j]) for k in range(i)):
                walk(p + [j])
    walk([]); return out


sym = automorphisms(); assert len(sym) == 4 and all(p[17] == 17 and all(p[p[i]] == i for i in range(N)) for p in sym)
assert all(abs(get(p[i], p[j]) - G[i, j]) < arb("1e-97") for p in sym for i, j in pairs)
det = lambda a, b, c: arb_mat([a, b, c]).det()
ref = next(t for t in combinations(range(N), 3) if abs(det(*[X[i] for i in t])) > arb("0.5"))
sign = lambda p: 1 if (det(*[X[p[i]] for i in ref]) * det(*[X[i] for i in ref])) > 0 else -1
mirrors = sorted(p for p in sym if sign(p) < 0); turn = [p for p in sym if sign(p) > 0 and p != tuple(range(N))]; assert len(mirrors) == 2 and len(turn) == 1


def unit(v):
    s = dot(v, v).sqrt(); return [a / s for a in v]


ez = X[17]; axis = []
for m in mirrors:       # the normal of the mirror, from the first pair that is moved, pointing to the smaller label
    i = min(i for i in range(N) if m[i] != i); axis.append(unit([a - b for a, b in zip(X[i], X[m[i]])]))
ex, ey = axis; assert all(abs(dot(a, b)) < arb("1e-96") for a, b in ((ex, ey), (ex, ez), (ey, ez)))
C = [[dot(r, e) for e in (ex, ey, ez)] for r in X]
S = {tuple(range(N)): (1, 1, 1), mirrors[0]: (-1, 1, 1), mirrors[1]: (1, -1, 1), turn[0]: (-1, -1, 1)}
assert all(abs(C[p[i]][k] - s[k] * C[i][k]) < arb("1e-95") for p, s in S.items() for i in range(N) for k in range(3))
# faces: the plane through each triangle has all other points strictly on one side; 21 - 57 + 38 = 2, so these are all faces of the hull
for t in faces:
    a, b, c = (C[i] for i in t); u = [(b[(k + 1) % 3] - a[(k + 1) % 3]) * (c[(k + 2) % 3] - a[(k + 2) % 3]) - (b[(k + 2) % 3] - a[(k + 2) % 3]) * (c[(k + 1) % 3] - a[(k + 1) % 3]) for k in range(3)]
    side = [dot(u, [x - y for x, y in zip(C[i], a)]) for i in range(N) if i not in t]; assert all(v > 0 for v in side) or all(v < 0 for v in side)
assert all(sum(set(e) <= set(t) for t in faces) == 2 for e in edges) and N - len(edges) + len(faces) == 2
E = sum(1 / (2 - 2 * dot(P[i], P[j])).sqrt() for i, j in pairs); scaled = E * arb(10) ** 100
floor = int((scaled - arb("1e-90")).floor().unique_fmpz()); assert arb(floor) < scaled - arb("1e-90") and scaled < arb(floor + 1)


def decimal(x):
    """x rounded to DIGITS decimals; exact zeros of the symmetric frame are written as 0"""
    if abs(x) < arb("1e-95"):
        return "0"
    n = int((x.mid() * arb(10) ** DIGITS + arb("0.5")).floor().unique_fmpz()); s = str(abs(n)).rjust(DIGITS + 1, "0"); return ("-" if n < 0 else "") + s[:-DIGITS] + "." + s[-DIGITS:]


orbits = sorted({tuple(sorted({p[i] for p in sym})) for i in range(N)})
data = dict(points=[[("1" if i == 17 and k == 2 else decimal(C[i][k])) for k in range(3)] for i in range(N)], digits=DIGITS, energy_floor=str(floor)[:-100] + "." + str(floor)[-100:],
            symmetries=[dict(permutation=list(p), signs=list(s)) for p, s in S.items()], orbits=[list(o) for o in orbits], edges=[list(e) for e in edges], faces=[list(t) for t in faces])
path = here / "minimizer.json"
if "write" in sys.argv[1:]:
    path.write_text("{\n" + ",\n".join('"%s": %s' % (k, json.dumps(v, separators=(", ", ": ")) if k not in ("points", "symmetries") else "[\n  " + ",\n  ".join(json.dumps(x) for x in v) + "\n]") for k, v in data.items()) + "\n}\n"); print("written")
have = json.loads(path.read_text()); assert set(have) == set(data) and all(have[k] == data[k] for k in data if k != "points")
for i in range(N):
    for k in range(3):
        assert abs(arb(have["points"][i][k]) - C[i][k]) < arb("1e-94")
Y = [[arb(v) for v in r] for r in have["points"]]; assert all(abs(dot(r, r) - 1) < arb("1e-93") for r in Y)
print("PASS: %d points in orbits of sizes %s, symmetry group of order 4 (C2v), hull with 57 edges and 38 triangles, coordinates of X_* within 1e-94 of the table," % (N, sorted(map(len, orbits))))
print("      %s < E(X_*) < the same number + 1e-100" % data["energy_floor"])
print("      smallest contact product %s, largest other product %s" % (min(float(G[e].mid()) for e in edges), max(float(G[e].mid()) for e in pairs if e not in edges)))
