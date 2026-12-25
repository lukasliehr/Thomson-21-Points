#!/usr/bin/env python3
"""Second, independent exact checker, written by the reviewer of 24 December 2026 (python-flint, monomial basis; shares with check4/check16 only
codec.expand, which unpacks the orbit-compressed JSON).  Run as a program it compares its result with check4.py.  Returns the bound B as a Fraction plus the parts."""
import json, lzma, sys, itertools, time
from fractions import Fraction
from flint import fmpq, fmpz, fmpq_poly, fmpq_mpoly_ctx, fmpz_mat, Ordering

ONE = fmpq(1)

def rat(s):
    if isinstance(s, bool): raise ValueError
    if isinstance(s, int): return fmpq(s)
    a = s.split('/')
    return fmpq(int(a[0]), int(a[1]) if len(a) == 2 else 1)

# x^p in the T-basis from x*T_m = (T_{m+1}+T_{|m-1|})/2
_M2C = [{0: fmpq(1)}]
def m2c(p):
    while len(_M2C) <= p:
        new = {}
        for m, c in _M2C[-1].items():
            if m == 0:
                new[1] = new.get(1, fmpq(0)) + c
            else:
                new[m + 1] = new.get(m + 1, fmpq(0)) + c / 2
                new[m - 1] = new.get(m - 1, fmpq(0)) + c / 2
        _M2C.append(new)
    return _M2C[p]

def mono_dict_to_cheb(d, nv):
    for v in range(nv):
        out = {}
        for e, c in d.items():
            for m, w in m2c(e[v]).items():
                k = e[:v] + (m,) + e[v + 1:]
                out[k] = out.get(k, 0) + c * w
        d = out
    return d

# integer coefficients of T_n in monomials
_T = [[1], [0, 1]]
def Tcoef(n):
    while len(_T) <= n:
        a = [0] + [2 * c for c in _T[-1]]
        for i, c in enumerate(_T[-2]): a[i] -= c
        _T.append(a)
    return _T[n]

def exps(nv, d):
    """all exponent vectors of total degree <= d ordered by (degree, lexicographic)"""
    L = [e for e in itertools.product(range(d + 1), repeat=nv) if sum(e) <= d] if nv <= 3 else None
    if L is None:
        L = [()]
        for _ in range(nv):
            L = [e + (k,) for e in L for k in range(d - sum(e) + 1)]
    return sorted(L, key=lambda e: (sum(e), e))

_CONV = {}
def conv(nv, d):
    """matrix (basis element -> monomials) for the Chebyshev products of degree <= d"""
    if (nv, d) not in _CONV:
        E = exps(nv, d); ix = {e: i for i, e in enumerate(E)}; n = len(E)
        M = [[0] * n for _ in range(n)]
        for r, e in enumerate(E):
            terms = {(): 1}
            for k in e:
                terms = {t + (j,): c * cc for t, c in terms.items() for j, cc in enumerate(Tcoef(k)) if cc}
            for t, c in terms.items(): M[r][ix[t]] += c
        _CONV[nv, d] = (E, fmpz_mat(M))
    return _CONV[nv, d]

def sum_of_squares(nv, deg, rows, e, ctx):
    """sum over rows of (row . basis)^2 / 4^e as fmpq_mpoly"""
    E, M = conv(nv, deg)
    if not rows: return ctx.from_dict({})
    assert all(len(r) == len(E) for r in rows)
    A = fmpz_mat([[int(x) for x in r] for r in rows]) * M
    G = A.transpose() * A
    out = {}
    n = len(E)
    for i in range(n):
        for j in range(i, n):
            g = int(G[i, j])
            if g:
                k = tuple(a + b for a, b in zip(E[i], E[j]))
                out[k] = out.get(k, 0) + (g if i == j else 2 * g)
    D = 4 ** e
    return ctx.from_dict({k: fmpq(v, D) for k, v in out.items() if v})

def mat(o, rows=None):
    assert set(o) == {"e", "m"} and isinstance(o["e"], int) and o["e"] >= 0
    m = o["m"]
    assert all(isinstance(x, int) and not isinstance(x, bool) for r in m for x in r)
    assert len({len(r) for r in m}) <= 1
    if rows is not None: assert len(m) == rows
    return m, o["e"]

C3 = fmpq_mpoly_ctx.get(('x', 3), Ordering.lex)
C6 = fmpq_mpoly_ctx.get(('y', 6), Ordering.lex)
X3, X6 = C3.gens(), C6.gens()
c3 = lambda q: C3.from_dict({(0, 0, 0): fmpq(q)}) if q else C3.from_dict({})
c6 = lambda q: C6.from_dict({(0,) * 6: fmpq(q)}) if q else C6.from_dict({})

def uni(coeffs, v):
    """polynomial in variable v of C3 from T-coefficients"""
    d = {}
    for j, c in enumerate(coeffs):
        if c:
            for i, t in enumerate(Tcoef(j)):
                if t:
                    k = [0, 0, 0]; k[v] = i; k = tuple(k)
                    d[k] = d.get(k, fmpq(0)) + c * t
    return C3.from_dict({k: c for k, c in d.items() if c})

def frac(q):
    return Fraction(int(q.p), int(q.q))

def bound(cert, clus, detail=None):
    n = cert["N"]
    assert cert["class_sizes"] == [1] * n
    P = {}
    for r in cert["pairs"]:
        a, b = r["a"], r["b"]
        assert 0 <= a < b < n and (a, b) not in P
        lo, hi, s0, s1 = map(rat, (r["lo"], r["hi"], r["s0"], r["s1"]))
        assert lo < hi and hi < 1 and 0 < s0 and s0 < s1
        # chord interval must enclose sqrt(2-2t) on [lo,hi]
        assert s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo
        sh = {}
        for k, v in r.get("shares", {}).items():
            c = int(k); assert 0 <= c < n and c not in (a, b) and c not in sh
            sh[c] = [fmpq(int(x), 2 ** v["e"]) for x in v["c"]]
        P[a, b] = dict(lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, s0=s0, s1=s1, extra=[rat(x) for x in r.get("extra", [])], sh=sh, minor=r.get("minor", {}))
    assert set(P) == set(itertools.combinations(range(n), 2))
    key = lambda i, j: (i, j) if i < j else (j, i)
    # rooted blocks: feature rows Y (n_feat x rank): F = Y Y^T / 4^e
    R = {}
    for r in cert.get("roots", []):
        a, k = r["a"], r["k"]
        assert (a, k) not in R and 0 <= a < n and k >= 0
        Y, e = mat(r["Y"], len(r["feats"]))
        fe = []
        for f in r["feats"]:
            if f == ["g"]:
                assert k == 0; fe.append(None)
            else:
                b, d = f; assert b != a and 0 <= b < n and d >= 0; fe.append((b, d))
        assert len(set(fe)) == len(fe)
        R[a, k] = (fe, Y, e, len(Y[0]) if Y else 0)
    kmax = max((k for _, k in R), default=-1)
    Z = {}
    for z in cert.get("zonal", []):
        assert z["n"] >= 1 and z["n"] not in Z
        V, e = mat(z["V"], n); Z[z["n"]] = (V, e)
    S = {}
    for t in cert.get("triples", []):
        T = tuple(t["t"]); assert T not in S and T[0] < T[1] < T[2]; S[T] = t["blocks"]

    # ------------------------------------------------ clusters
    EDG = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    G = clus["permutations"]; assert G and all(sorted(p) == list(range(n)) for p in G)
    for p in G:
        for (a, b), r in P.items():
            s = P[key(p[a], p[b])]; assert s["lo"] == r["lo"] and s["hi"] == r["hi"]
    H = {}         # H[triple][(i,j,k)] in Chebyshev coordinates of the sorted triple
    loss = fmpq(0)
    nclus = 0
    assert not clus.get("hypotheses")
    for rec in clus["clusters"]:
        v = rec["v"]; assert len(v) == 4 and sorted(set(v)) == v
        nclus += 1
        t = [X6[q] * P[v[a], v[b]]["rad"] + c6(P[v[a], v[b]]["mid"]) for q, (a, b) in enumerate(EDG)]
        a_, b_, c_, d_, e_, f_ = t
        det4 = (c6(1) - a_**2 - b_**2 - c_**2 - d_**2 - e_**2 - f_**2 + 2 * (a_ * b_ * d_ + a_ * c_ * e_ + b_ * c_ * f_ + d_ * e_ * f_)
                + a_**2 * f_**2 + b_**2 * e_**2 + c_**2 * d_**2 - 2 * (a_ * c_ * d_ * f_ + a_ * b_ * e_ * f_ + b_ * c_ * d_ * e_))
        Pc = C6.from_dict({})
        for bl in rec["blocks"]:
            rows, e = mat(bl["F"])
            s = sum_of_squares(6, bl["deg"], rows, e, C6)
            w = bl["w"]
            if w == "one": W = c6(1)
            elif w[0] == "box": W = c6(1) - X6[w[1]]**2
            elif w[0] == "minor":
                i, j, k = w[1]
                u, vv, ww = (t[EDG.index(q)] for q in ((i, j), (i, k), (j, k)))
                W = c6(1) + 2 * u * vv * ww - u**2 - vv**2 - ww**2
            else: raise ValueError(w)
            Pc = Pc + s * W
        m = rec["q"]
        if m:
            E, M = conv(6, m["deg"])
            row = fmpz_mat([[int(x) for x in m["m"]]]) * M
            qp = C6.from_dict({E[i]: fmpq(int(row[0, i]), 2 ** m["e"]) for i in range(len(E)) if int(row[0, i])})
            Pc = Pc + qp * det4
        ch = mono_dict_to_cheb({tuple(int(z) for z in k): c for k, c in Pc.to_dict().items()}, 6)
        for e, c in ch.items():
            if not c: continue
            used = [EDG[q] for q in range(6) if e[q]]
            verts = sorted(set(itertools.chain(*used)))
            if len(verts) > 3:
                loss += abs(c); continue
            # same convention as the checker: first triple (lexicographic) that contains the support
            Tpos = next(T for T in itertools.combinations(range(4), 3) if set(verts) <= set(T))
            for p in G:
                lab = {q: p[v[q]] for q in Tpos}
                trip = tuple(sorted(lab.values()))
                slot = {(trip[0], trip[1]): 0, (trip[0], trip[2]): 1, (trip[1], trip[2]): 2}
                k = [0, 0, 0]
                for q in range(6):
                    if e[q]:
                        k[slot[key(lab[EDG[q][0]], lab[EDG[q][1]])]] = e[q]
                k = tuple(k); D = H.setdefault(trip, {})
                D[k] = D.get(k, fmpq(0)) + c / len(G)

    # ------------------------------------------------ triples
    tsum = fmpq(0); tl1 = fmpq(0); NT = {}
    Tpoly = lambda d, v: uni([0] * d + [fmpq(1)], v)
    for T in itertools.combinations(range(n), 3):
        a, b, c = T
        pr = [P[a, b], P[a, c], P[b, c]]
        t = [X3[q] * pr[q]["rad"] + c3(pr[q]["mid"]) for q in range(3)]
        poly = C3.from_dict({})
        for q, third in ((0, c), (1, b), (2, a)):
            if third in pr[q]["sh"]: poly = poly + uni(pr[q]["sh"][third], q)
        for root, i, qi, j, qj, qij in ((a, b, 0, c, 1, 2), (b, a, 0, c, 2, 1), (c, a, 1, b, 2, 0)):
            u, vv, ww = t[qi], t[qj], t[qij]
            Q0, Q1 = c3(1), ww - u * vv
            for k in range(kmax + 1):
                Qk = Q0 if k == 0 else Q1
                if k >= 1:
                    Q0, Q1 = Q1, 2 * (ww - u * vv) * Q1 - (c3(1) - u**2) * (c3(1) - vv**2) * Q0
                blk = R.get((root, k))
                if blk is None: continue
                fe, Y, e, rk = blk
                form = C3.from_dict({})
                fi = [(x, f) for x, f in enumerate(fe) if f is None or f[0] == i]
                fj = [(x, f) for x, f in enumerate(fe) if f is None or f[0] == j]
                if not fi or not fj: continue
                di = max(0 if f is None else f[1] for _, f in fi); dj = max(0 if f is None else f[1] for _, f in fj)
                for l in range(rk):
                    ci = [0] * (di + 1); cj = [0] * (dj + 1)
                    for x, f in fi: ci[0 if f is None else f[1]] += Y[x][l]
                    for x, f in fj: cj[0 if f is None else f[1]] += Y[x][l]
                    if any(ci) and any(cj):
                        form = form + uni([fmpq(z) for z in ci], qi) * uni([fmpq(z) for z in cj], qj)
                poly = poly - 2 * Qk * form * fmpq(1, 4 ** e)
        for bl in S.get(T, []):
            U, e = mat(bl["U"])
            ncol = len(U[0]) if U else 0
            rows = [[U[p][col] for p in range(len(U))] for col in range(ncol)]
            s = sum_of_squares(3, bl["deg"], rows, e, C3)
            w = bl["w"]
            if w == "one": W = c3(1)
            elif w == "det": W = c3(1) + 2 * t[0] * t[1] * t[2] - t[0]**2 - t[1]**2 - t[2]**2
            else:
                x = X3[int(w[2])]
                W = {"lo": c3(1) + x, "hi": c3(1) - x, "bp": c3(1) - x**2}[w[:2]]
            poly = poly - W * s
        N = mono_dict_to_cheb({tuple(int(z) for z in k): cc for k, cc in poly.to_dict().items()}, 3)
        for k, cc in H.get(T, {}).items(): N[k] = N.get(k, fmpq(0)) - cc
        c0 = N.get((0, 0, 0), fmpq(0)); l1 = sum((abs(x) for k, x in N.items() if k != (0, 0, 0)), fmpq(0))
        tsum += c0 - l1; tl1 += l1
        if detail is not None: NT[T] = N
    # ------------------------------------------------ constants
    rsum = fmpq(0)
    for (a, k), (fe, Y, e, rk) in R.items():
        for x, f in enumerate(fe):
            for y, g in enumerate(fe):
                if f is None and g is None: rsum += fmpq(sum(p * q for p, q in zip(Y[x], Y[y])), 4 ** e)
    zsum = fmpq(0)
    for m, (V, e) in Z.items(): zsum += fmpq(sum(x * x for r in V for x in r), 4 ** e)
    # ------------------------------------------------ pairs
    msum = fmpq(0); epsd = {}
    xi = fmpq_poly([0, 1])
    for (a, b), pr in P.items():
        s = fmpq_poly([(pr["s0"] + pr["s1"]) / 2, (pr["s1"] - pr["s0"]) / 2])
        t = 1 - s * s / 2
        x = (t - pr["mid"]) / pr["rad"]
        # Chebyshev polynomials of x and Legendre polynomials of t as polynomials in xi
        need = 1 + max([len(c) for c in pr["sh"].values()] + [f[1] + 1 for r in (a, b) for k in range(kmax + 1) if (r, k) in R for f in R[r, k][0] if f is not None] + [1])
        Tx = [fmpq_poly([1]), x]
        while len(Tx) < need: Tx.append(2 * x * Tx[-1] - Tx[-2])
        K = fmpq_poly([0])
        for c, co in pr["sh"].items():
            for j, q in enumerate(co):
                if q: K += q * Tx[j]
        for root, o in ((a, b), (b, a)):
            for k in range(kmax + 1):
                blk = R.get((root, k))
                if blk is None: continue
                fe, Y, e, rk = blk
                q = fmpq_poly([0])
                for l in range(rk):
                    val = fmpq_poly([0]); rho = 0
                    for y, f in enumerate(fe):
                        if f is None: val += Y[y][l]; rho += Y[y][l]
                        elif f[0] == o and Y[y][l]: val += Y[y][l] * Tx[f[1]]
                    q += val * val
                    if k == 0: q += 2 * rho * val
                K += (1 - t * t) ** k * q / fmpz(4 ** e)
        ex = fmpq_poly([0])
        for q in reversed(pr["extra"]): ex = ex * t + q
        K -= ex
        L0, L1 = fmpq_poly([1]), t
        for m in range(1, max(Z, default=0) + 1):
            if m in Z:
                V, e = Z[m]; K += fmpq(2 * sum(p * q for p, q in zip(V[a], V[b])), 4 ** e) * L1
            L0, L1 = L1, ((2 * m + 1) * t * L1 - m * L0) / (m + 1)
        r = 1 - s * K
        for kk, sg in (("lo", 1), ("hi", -1)):
            if kk in pr["minor"]:
                V, e = mat(pr["minor"][kk])
                rk = len(V[0]) if V else 0
                Tq = [fmpq_poly([1]), xi]
                while len(Tq) < len(V): Tq.append(2 * xi * Tq[-1] - Tq[-2])
                sig = fmpq_poly([0])
                for l in range(rk):
                    val = fmpq_poly([0])
                    for j in range(len(V)):
                        if V[j][l]: val += V[j][l] * Tq[j]
                    sig += val * val
                r -= (1 + sg * xi) * sig / fmpz(4 ** e)
        ch = {}
        for i, q in enumerate(r.coeffs()):
            for m, w in m2c(i).items(): ch[m] = ch.get(m, fmpq(0)) + q * w
        rmin = ch.get(0, fmpq(0)) - sum((abs(q) for m, q in ch.items() if m), fmpq(0))
        eps = -rmin / pr["s0"] if rmin < 0 else fmpq(0)
        msum += eps; epsd[a, b] = eps
    B = tsum - rsum - zsum - msum - loss
    out = dict(bound=frac(B), triple_sum=frac(tsum), triple_l1=frac(tl1), root_sum=frac(rsum), zonal_sum=frac(zsum), minor_sum=frac(msum), cluster_loss=frac(loss), nclus=nclus)
    if detail is not None: detail.update(N=NT, eps=epsd, P=P, H=H)
    return out

if __name__ == "__main__":
    # python3 -B independent_check.py [certificate names without extension]
    from pathlib import Path
    here = Path(__file__).resolve().parent
    if not __debug__: raise RuntimeError("Enable assertions")
    sys.path[:0] = [str(here.parent / 'push' / 'entry'), str(here)]
    import codec, check16, check4
    try: check16.use_gmpy2()
    except Exception: pass
    files = sorted({c["certificate"][:-3] for c in json.load(open(here / 'certificates' / 'cells.json'))}); names = sys.argv[1:] or files; good = True
    assert set(names) <= set(files), "unknown certificate"
    for name in names:
        t0 = time.time()
        cert = codec.expand(json.loads(lzma.open(here / 'certificates' / (name + '.xz')).read()))
        clus = json.loads(lzma.open(here / 'certificates' / (name + '.clusters.xz')).read())
        r = check4.verify(check16.Cert(cert), clus); t1 = time.time()
        m = bound(cert, clus); t2 = time.time(); parts = ("bound", "triple_sum", "triple_l1", "root_sum", "zonal_sum", "minor_sum", "cluster_loss")
        same = all(check16.as_fraction(r[k]) == m[k] for k in parts); good = good and same
        print(name, "identical rational bound and parts," if same else "DIFFERENT:", "B = %.15f" % float(m["bound"]), "check4 %.0f s, independent %.0f s" % (t1 - t0, t2 - t1), flush=True)
    if not good: raise SystemExit("FAIL")
    print("PASS: check4.py and this program return identical rational numbers for", " ".join(names))
