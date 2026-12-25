"""Exact replay of all stopping cells listed in certificates/cells.json:   python3 -B verify_cells.py [name ...]

For a cell let I be the box: the envelope D intersected with the listed intervals and all their images under the listed permutations.
For every ball b of the cell let c_b be the products of the listed row-normalized table after the listed relabelling, and
delta_b(Y)^2 = sum_{i<j} (t_ij - c_b,ij)^2.  The certificate proves, for every labelled tuple of unit vectors with products in I,
    E(Y) + sum_{i<j} q_ij(t_ij) >= B,
and the script checks that the quadratics q_ij agree with - sum_b lambda_b (t - c_b,ij)^2 up to a total error e on [-1,1], and that
    U - B + e < sum_b lambda_b r_b^2.
If the cell has a relabelling "via" = p, the certificate is applied to Y' = (Y_p(0), ..., Y_p(20)), whose products t'_ij = t_p(i)p(j) must lie in
the intervals of the certificate for every Y in the box; energy and conclusion do not depend on the labels.
Hence E(Y) <= U implies delta_b(Y) < r_b for at least one ball b (without balls: E(Y) > U in the whole box), and the local theorem for that ball applies:
saddle (Z), r = .6462: gate/annulus.py;   second (T), r = .6195: tball/annulus_T.py.
W1, W2, V1..V6 (further points of the valley floor), r between .5015 and .5937: tball/annulus_B.py.
Uses check4.py here and push/entry/{check16,codec}.py, bridge/saddle.txt, push/stationary/second.txt of this repository. gmpy2 is optional."""
import json, lzma, sys, time
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
here = Path(__file__).resolve().parent
entry = here.parent / "push" / "entry"
sys.path[:0] = [str(entry), str(here)]
import check16, codec, check4
if not __debug__:
    raise RuntimeError("Enable assertions")
try:
    check16.use_gmpy2()
except Exception:
    pass
fr = check16.as_fraction
data = json.loads((here / "certificates" / "envelope.json").read_text())
pairs = list(combinations(range(21), 2))
U = Q("167.6416224")
TABLE = {"saddle": here.parent / "bridge" / "saddle.txt", "second": here.parent / "push" / "stationary" / "second.txt"}
LIMIT = {"saddle": Q("0.6462"), "second": Q("0.6195")}      # product radii proved by gate/annulus.py and tball/annulus_T.py
for _name, _r in (("W1", "0.5931"), ("W2", "0.5674"), ("V1", "0.5015"), ("V2", "0.5594"), ("V3", "0.5936"), ("V4", "0.5804"), ("V5", "0.5802"), ("V6", "0.5937")):
    TABLE[_name], LIMIT[_name] = here / "tball" / (_name + ".txt"), Q(_r)      # tball/annulus_B.py centre=_name, see tball/annulus_*.log


def products(name, perm):
    """rational numbers within 1e-20 of the products of the row-normalized table, new label i carrying old label perm[i]"""
    X = [[int(v) for v in row.split()] for row in TABLE[name].read_text().splitlines()]
    assert len(X) == 21 and sorted(perm) == list(range(21))
    X = [X[k] for k in perm]
    out = {}
    for i, j in pairs:
        d, m = sum(a * b for a, b in zip(X[i], X[j])), sum(a * a for a in X[i]) * sum(b * b for b in X[j])
        g = 10**21
        root = isqrt(d * d * g * g // m)                 # floor(|d| / sqrt(m) * g), error below 1/g
        out[i, j] = Q(root if d >= 0 else -root, g)
    return out


def verify(c):
    t0 = time.time()
    ct = codec.unpack(here / "certificates" / c["certificate"])
    clusters = json.loads(lzma.open(here / "certificates" / c["clusters"]).read())
    perms = c["permutations"]
    assert ct.sizes == [1] * 21 and set(ct.edges) == set(pairs)
    assert all(sorted(p) == list(range(21)) for p in perms) and list(range(21)) in perms
    lo = {e: Q(a, 10**6) for e, (a, b) in zip(pairs, data["envelope"])}
    hi = {e: Q(b, 10**6) for e, (a, b) in zip(pairs, data["envelope"])}
    for key, (a, b) in c["box"].items():
        i, j = map(int, key.split(","))
        for p in perms:
            e = (min(p[i], p[j]), max(p[i], p[j]))
            lo[e], hi[e] = max(lo[e], Q(a)), min(hi[e], Q(b))
    if c.get("via"):
        p = c["via"]
        assert sorted(p) == list(range(21))
        old = {(i, j): (min(p[i], p[j]), max(p[i], p[j])) for i, j in pairs}
        lo, hi = {e: lo[old[e]] for e in pairs}, {e: hi[old[e]] for e in pairs}
    for e in pairs:
        assert fr(ct.pair[e]["lo"]) <= lo[e] and fr(ct.pair[e]["hi"]) >= hi[e], e
    balls = []
    for b in c["balls"]:
        r = Q(b["radius"])
        assert 0 < r <= LIMIT[b["table"]] and Q(b["lambda"]) > 0
        balls.append((Q(b["lambda"]), products(b["table"], b.get("relabel", list(range(21)))), r))
    err = Q(0)
    for e in pairs:
        have = [fr(v) for v in ct.pair[e]["extra"]] + [Q(0)] * 3
        assert not any(have[3:])
        want = [-sum(l * g[e] ** 2 for l, g, _ in balls), 2 * sum(l * g[e] for l, g, _ in balls), -sum(l for l, _, _ in balls)]
        err += sum(abs(a - b) for a, b in zip(have, want))
    err += Q(1, 10**15)                                    # rounding of the products, 210 pairs, lambda < 1
    assert all(l < 1 for l, _, _ in balls) and not clusters.get("hypotheses")
    B = fr(check4.verify(ct, clusters)["bound"])
    margin = sum(l * r * r for l, _, r in balls) - (U - B + err)
    print(c["name"], ": E + quadratic terms >= %s, quadratic terms matched to %.1e, margin %s, %d cluster orbits, %.0f s"
          % (check16.dec_floor(B, 12), float(err), check16.dec_floor(margin, 9), len(clusters["clusters"]), time.time() - t0), flush=True)
    assert margin > 0
    where = ", ".join("%s <= t(%s) <= %s" % (a, k, b) for k, (a, b) in sorted(c["box"].items())) + (" and all images under %d relabellings" % len(perms) if len(perms) > 1 else "")
    if balls:
        print("PASS %s: Y in D, %s, E(Y) <= U ==> Y lies in one of the %d listed certified balls (%s)"
              % (c["name"], where, len(balls), ", ".join(sorted({b["table"] for b in c["balls"]}))), flush=True)
    else:
        print("PASS %s: Y in D, %s ==> E(Y) > U" % (c["name"], where), flush=True)


if __name__ == "__main__":
    cells = json.loads((here / "certificates" / "cells.json").read_text())
    assert len({c["name"] for c in cells}) == len(cells)
    for c in cells:
        if len(sys.argv) < 2 or c["name"] in sys.argv[1:]:
            verify(c)
    unknown = set(sys.argv[1:]) - {c["name"] for c in cells}
    if unknown:
        raise SystemExit("FAIL: unknown cell names " + ", ".join(sorted(unknown)))
