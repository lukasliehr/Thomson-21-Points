"""Floating-point cross-check of check4.py: at real configurations the triple polynomials h_T extracted by the checker must add up to
the directly evaluated weighted squares of all cluster images (up to the four-point remainder), and the certified inequality must hold."""
import json, lzma, sys
from itertools import combinations
from pathlib import Path
import numpy as np
here = Path(__file__).resolve().parent
entry = here.parent / "push" / "entry"
sys.path[:0] = [str(entry), str(here)]
import check16, codec, check4
try:
    check16.use_gmpy2()
except Exception:
    pass
CH = np.polynomial.chebyshev
ct = codec.unpack(here / "certificates" / "Nrr.xz")
obj = json.loads(lzma.open(here / "certificates" / "Nrr.clusters.xz").read())
acc, loss = check4.cluster_terms(ct, obj)
B = float(check4.verify(ct, obj)["bound"])
Z = np.loadtxt(here.parent / "bridge" / "saddle.txt"); Z /= np.linalg.norm(Z, axis=1)[:, None]
rng = np.random.default_rng(5)
box = {e: (float(r["mid"]), float(r["rad"])) for e, r in ct.pair.items()}
G = obj["permutations"]
for trial in range(6):
    Y = Z + rng.normal(size=Z.shape) * (0 if trial == 0 else .015 * trial)
    Y /= np.linalg.norm(Y, axis=1)[:, None]
    t = Y @ Y.T
    x = lambda i, j: (t[i, j] - box[min(i, j), max(i, j)][0]) / box[min(i, j), max(i, j)][1]
    direct = 0.
    for rec in obj["clusters"]:
        for p in G:
            v = [p[a] for a in rec["v"]]
            xs = np.array([x(v[a], v[b]) for a, b in check4.ED]); T = CH.chebvander(xs, 6)
            for b in rec["blocks"]:
                E = np.array(check4.basis(b["deg"])); phi = np.prod(T[np.arange(6), E], 1)
                F = np.array(b["F"]["m"], float) * 2. ** -b["F"]["e"]
                s = np.sum((F @ phi) ** 2)
                if b["w"] == "one": w = 1.
                elif b["w"][0] == "box": w = 1 - xs[b["w"][1]] ** 2
                else: w = np.linalg.det(t[np.ix_([v[a] for a in b["w"][1]], [v[a] for a in b["w"][1]])])
                direct += w * s / len(G)
    viah = 0.
    for (a, b, c), h in acc.items():
        V = [CH.chebvander(np.array([x(*e)]), 6)[0] for e in ((a, b), (a, c), (b, c))]
        viah += sum(float(q) * V[0][i] * V[1][j] * V[2][k] for (i, j, k), q in h.items())
    ex = sum(sum(float(q) * t[e] ** m for m, q in enumerate(r["extra"])) for e, r in ct.pair.items())
    E_ = sum((2 - 2 * t[i, j]) ** -.5 for i, j in combinations(range(21), 2))
    inside = all(abs(x(*e)) <= 1 for e in ct.pair)
    print("trial %d inside the cell %s: squares %.9f, triple polynomials %.9f, difference %.1e (allowed %.1e) | energy with penalty minus bound %.6f" % (trial, inside, direct, viah, direct - viah, float(loss), E_ + ex - B))
    assert abs(direct - viah) <= (float(loss) + 1e-9) * (1 if inside else 1e6)
    assert not inside or E_ + ex >= B
print("PASS")
