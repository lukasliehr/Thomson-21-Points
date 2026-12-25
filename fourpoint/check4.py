#!/usr/bin/env python3
"""Exact checker for a three-point certificate (format N16-typed-cert-1) together with four-point clusters.

    python3 check4.py CERT.json[.gz] CLUSTERS.json[.xz|.gz] [--target P/Q] [--cfg CFG.json]

Statement proved.  Let y_1..y_n be unit vectors in R^3 whose products t_ij lie in the intervals [lo_ij, hi_ij] of the certificate.
Then  sum_{i<j} ( f(t_ij) + extra_ij(t_ij) ) >= B,  f(t) = (2-2t)^(-1/2),  with the number B printed below.

Reason.  check16.py proves this from polynomial identities  P_T = shares - 2 rooted forms - weighted squares  on every triple T.
A cluster is a set c of four labels a<b<c<d with the box coordinates x_e in [-1,1] of its six products and
    P_c(x) = sum_w  w(x) |F_w phi(x)|^2,   w = 1,  1-x_e^2  or the 3x3 minor 1+2uvw-u^2-v^2-w^2 of a triple of c,
or w = a hypothesis polynomial of the products inside c (listed in the cluster file and printed; it is part of the statement),
which is nonnegative on configurations of the cell that satisfy the hypotheses and all their images under G.  The 4x4 Gram determinant D_c vanishes on R^3.  Expand
    P_c + q_c D_c = sum_{T in c} h_{c,T} + r_c
in products of Chebyshev polynomials, where r_c collects the products that are not supported on a triple; |r_c| <= sum |coefficients|.
For a list G of permutations that preserve all intervals and added polynomials put h_T = (1/|G|) sum over images of the clusters.
Then sum_T h_T >= - sum_c |r_c|_1, so P_T may be replaced by P_T - h_T in the argument of check16.py at the cost sum_c |r_c|_1.
All arithmetic is exact (rational numbers).  G need not be a group.
"""
import gzip, itertools, json, lzma, sys, time, hashlib
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check16
from check16 import need, isint, intmat
ED = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
TR = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
O6 = (0,) * 6


def expo(d, v):
    return [(a,) for a in range(d + 1)] if v == 1 else [(a,) + r for a in range(d + 1) for r in expo(d - a, v - 1)]


def basis(d):
    """exponents of the products T_e1(x_1)...T_e6(x_6) of total degree <= d, by degree and then lexicographically"""
    return sorted(expo(d, 6), key=lambda e: (sum(e), e))


def cmul(p, q):
    """product of two polynomials given in the basis of Chebyshev products (dictionaries, exact)"""
    Q = check16.Q
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            terms = [((), x * y)]
            for u, v in zip(a, b):
                if u and v:
                    terms = [(e + (abs(u - v),), c / 2) for e, c in terms] + [(e + (u + v,), c / 2) for e, c in terms]
                else:
                    terms = [(e + (u + v,), c) for e, c in terms]
            for e, c in terms:
                out[e] = out.get(e, Q(0)) + c
    return out


def cadd(p, q, s=1):
    for e, c in q.items():
        p[e] = p.get(e, 0) + s * c
    return p


def square(E, F, den):
    """|F phi|^2 in the Chebyshev product basis, phi the products with exponents E, F a list of integer rows"""
    Q = check16.Q
    n = len(E)
    cols = [[r[j] for r in F] for j in range(n)]
    acc = {}
    for i in range(n):
        for j in range(i + 1):
            v = sum(map(int.__mul__, cols[i], cols[j]))
            if not v:
                continue
            if i != j:
                v *= 2
            m = sum(1 for a, b in zip(E[i], E[j]) if a and b)
            v <<= 6 - m
            terms = [()]
            for a, b in zip(E[i], E[j]):
                terms = [e + (c,) for e in terms for c in ((abs(a - b), a + b) if a and b else (a + b,))]
            for e in terms:
                acc[e] = acc.get(e, 0) + v
    return {e: Q(v, 64 * den) for e, v in acc.items() if v}


def hypothesis(hyp, vs, t):
    """a hypothesis {"name":.., "terms":[[coefficient, [[i,j],...]],..]} as a polynomial in the scaled products of the cluster vs"""
    P = {}
    for c, prs in hyp["terms"]:
        M = {O6: check16.rat(c, "hypothesis coefficient")}
        for i, j in prs:
            need(i in vs and j in vs and i != j, "hypothesis: a product outside the cluster")
            M = cmul(M, t[ED.index(tuple(sorted((vs.index(i), vs.index(j)))))])
        cadd(P, M)
    return P


def cluster_poly(rec, pair, hyps=()):
    """exact P_c + q_c D_c; pair: dict of the certificate's pair records"""
    Q = check16.Q
    vs = rec["v"]
    need(isinstance(vs, list) and len(vs) == 4 and all(isint(x) for x in vs) and vs == sorted(set(vs)), "cluster: four increasing labels expected")
    h = rec["h"]
    need(isint(h) and 2 <= h <= 6, "cluster: bad degree")
    one = {O6: Q(1)}
    t = []
    for q, (a, b) in enumerate(ED):
        pr = pair[(vs[a], vs[b])]
        t.append({O6: pr["mid"], tuple(1 if z == q else 0 for z in range(6)): pr["rad"]})
    G = [[one if a == b else t[ED.index((min(a, b), max(a, b)))] for b in range(4)] for a in range(4)]

    def det(M):
        if len(M) == 1:
            return dict(M[0][0])
        out = {}
        for c in range(len(M)):
            cadd(out, cmul(M[0][c], det([r[:c] + r[c + 1:] for r in M[1:]])), (-1) ** c)
        return out
    P = {}
    for bl in rec["blocks"]:
        need(isinstance(bl, dict) and set(bl) == {"w", "deg", "F"}, "cluster: a block has not the keys w, deg, F")
        w, deg = bl["w"], bl["deg"]
        need(isint(deg) and 0 <= deg <= h, "cluster: bad block degree")
        E = basis(deg)
        F, e = intmat(bl["F"], "cluster block")
        if not F:
            continue
        need(len(F[0]) == len(E), "cluster: wrong number of columns")
        S = square(E, F, 4 ** e)
        if w == "one":
            W = one
        elif isinstance(w, list) and len(w) == 2 and w[0] == "box" and isint(w[1]) and 0 <= w[1] < 6:
            W = {O6: Q(1, 2), tuple(2 if z == w[1] else 0 for z in range(6)): Q(-1, 2)}
        elif isinstance(w, list) and len(w) == 2 and w[0] == "minor" and w[1] in [list(T) for T in TR]:
            W = det([[G[a][b] for b in w[1]] for a in w[1]])
        elif isinstance(w, list) and len(w) == 2 and w[0] == "hyp" and isint(w[1]) and 0 <= w[1] < len(hyps):
            W = hypothesis(hyps[w[1]], vs, t)
        else:
            raise check16.Reject(f"cluster: unknown weight {w!r}")
        cadd(P, cmul(S, W))
    m = rec["q"]
    if m:
        E = basis(m["deg"])
        (row,), e = intmat({"e": m["e"], "m": [m["m"]]}, "cluster multiplier")
        need(len(row) == len(E), "cluster: wrong multiplier length")
        cadd(P, cmul({x: Q(c, 2 ** e) for x, c in zip(E, row) if c}, det(G)))
    return P


def split(P):
    """P = sum_T h_T + r: h_T as dictionaries in the three coordinates of T, and |r|_1"""
    Q = check16.Q
    H = {T: {} for T in TR}
    loss = Q(0)
    for e, c in P.items():
        if not c:
            continue
        nz = [q for q in range(6) if e[q]]
        T = next((T for T in TR if all(set(ED[q]) <= set(T) for q in nz)), None)
        if T is None:
            loss += abs(c)
            continue
        k = tuple(e[ED.index(p)] for p in ((T[0], T[1]), (T[0], T[2]), (T[1], T[2])))
        H[T][k] = H[T].get(k, Q(0)) + c
    return H, loss


def images(vs, H, G, acc):
    """add the images of the polynomials h_T under the permutations, divided by their number"""
    for p in G:
        for T, h in H.items():
            lab = [p[vs[i]] for i in T]
            t2 = tuple(sorted(lab))
            src = [(lab[0], lab[1]), (lab[0], lab[2]), (lab[1], lab[2])]
            dst = [(t2[0], t2[1]), (t2[0], t2[2]), (t2[1], t2[2])]
            pos = [dst.index((min(a, b), max(a, b))) for a, b in src]
            tgt = acc.setdefault(t2, {})
            for e, c in h.items():
                k = [0, 0, 0]
                for q in range(3):
                    k[pos[q]] = e[q]
                k = tuple(k)
                tgt[k] = tgt.get(k, 0) + c / len(G)


def load(path):
    raw = Path(path).read_bytes()
    if str(path).endswith(".xz"):
        data = lzma.decompress(raw)
    elif str(path).endswith(".gz"):
        data = gzip.decompress(raw)
    else:
        data = raw
    return json.loads(data), hashlib.sha256(raw).hexdigest()


_PAIR = None
_HYP = ()


def _one(rec):
    H, l = split(cluster_poly(rec, _PAIR, _HYP))
    return rec["v"], H, l


def cluster_terms(ct, obj, log=None, jobs=1):
    """h_T for all triples and the total loss; jobs > 1 expands the clusters in parallel processes"""
    Q = check16.Q
    need(isinstance(obj, dict) and obj.get("format") == "four-point-clusters-1" and {"format", "permutations", "clusters"} <= set(obj) <= {"format", "permutations", "clusters", "hypotheses"}, "clusters: bad format")
    n = ct.C
    need(ct.sizes == [1] * n, "clusters: every class must be a single point")
    G = obj["permutations"]
    need(isinstance(G, list) and G and all(isinstance(p, list) and sorted(p) == list(range(n)) for p in G), "clusters: bad permutations")
    for p in G:
        for (a, b), r in ct.pair.items():
            s = ct.pair[(min(p[a], p[b]), max(p[a], p[b]))]
            need(r["lo"] == s["lo"] and r["hi"] == s["hi"], "clusters: a permutation does not preserve the intervals")
    acc = {}
    loss = Q(0)
    global _PAIR, _HYP
    _PAIR, _HYP = ct.pair, obj.get("hypotheses", [])
    if jobs > 1:
        import multiprocessing
        with multiprocessing.get_context("fork").Pool(jobs) as pool:
            parts = pool.map(_one, obj["clusters"], chunksize=1)
    else:
        parts = map(_one, obj["clusters"])
    for v, H, l in parts:
        loss += l
        images(v, H, G, acc)
        if log:
            log(f"  cluster {tuple(v)}: four-point remainder {float(l):.2e}")
    return acc, loss


def verify(ct, obj, log=None, jobs=1):
    Q = check16.Q
    acc, loss = cluster_terms(ct, obj, log, jobs)
    res = {"cluster_loss": loss}
    tsum = tl1 = tmax = Q(0)
    for t in ct.triples:
        N = check16.pmono_to_cheb(check16.triple_poly(ct, t))
        for e, c in acc.get(t, {}).items():
            N[e] = N.get(e, Q(0)) - c
        c0 = N.get((0, 0, 0), Q(0))
        l1 = sum((abs(v) for e, v in N.items() if e != (0, 0, 0)), Q(0))
        tsum += c0 - l1
        tl1 += l1
        tmax = max(tmax, l1)
    rsum = Q(0)
    for (a, k), blk in ct.root.items():
        if k == 0:
            gs = [j for j, (cl, _) in enumerate(blk["feats"]) if cl == "g"]
            rsum += ct.sizes[a] * Q(sum(blk["F"][g][h] for g in gs for h in gs), blk["den"])
    zsum = Q(0)
    for n, z in ct.zon.items():
        zsum += Q(sum(ct.sizes[a] * z["Cm"][a][a] for a in range(ct.C)), z["den"])
    msum = Q(0)
    for (a, b) in ct.edges:
        eps, _ = check16.minorant_loss(ct, a, b, check16.pair_poly(ct, a, b))
        msum += eps
    res.update(triple_sum=tsum, triple_l1=tl1, triple_l1_max=tmax, root_sum=rsum, zonal_sum=zsum, minor_sum=msum, bound=tsum - rsum - zsum - msum - loss)
    return res


def main(argv):
    check16.use_gmpy2()
    t0 = time.time()
    args = [a for a in argv if not a.startswith("--")]
    opt = {argv[i]: argv[i + 1] for i in range(len(argv) - 1) if argv[i].startswith("--")}
    args = [a for a in args if a not in opt.values()]
    cert, h1 = load(args[0])
    clus, h2 = load(args[1])
    ct = check16.Cert(cert)
    print("certificate", args[0], h1)
    print("clusters   ", args[1], h2, "(", len(clus["clusters"]), "orbits,", len(clus["permutations"]), "permutations )")
    for k, h in enumerate(clus.get("hypotheses", [])):
        print("hypothesis", k, h["name"], "and its images under the permutations:", " + ".join(str(c) + "".join(" t(%d,%d)" % tuple(e) for e in prs) for c, prs in h["terms"]), ">= 0")
    print("added polynomials:", "none" if all(not any(r["extra"]) for r in ct.pair.values()) else "present, the bound is for the energy plus these terms")
    if "--cfg" in opt:
        print("cell file comparison:", check16.compare_cfg(ct, opt["--cfg"]))
    r = verify(ct, clus, print if "--log" in argv else None, int(opt.get("--jobs", 1)))
    for k in ("triple_sum", "triple_l1", "triple_l1_max", "root_sum", "zonal_sum", "minor_sum", "cluster_loss"):
        print(f"  {k:14s} {float(r[k]):.12g}")
    print("CERTIFIED LOWER BOUND  B >=", check16.dec_floor(r["bound"], 15))
    ok = True
    if "--target" in opt:
        tg = check16.rat(opt["--target"], "--target")
        ok = r["bound"] > tg
        print("target", opt["--target"], " B - target >=", check16.dec_floor(r["bound"] - tg, 15), "PROVED" if ok else "not proved")
    print("time %.1f s" % (time.time() - t0))
    return 0 if ok else 1


if __name__ == "__main__":
    if not __debug__:
        sys.exit("do not run with -O")
    sys.exit(main(sys.argv[1:]))
