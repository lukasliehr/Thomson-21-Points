"""Restricted programs of the typed bound (tby.py): the program of degree D with the variables of its certificate set to
zero on the triple types that a rule calls "low".  Used by enum16solve.py for the cheaper first tries of the campaign
for 15 points (PLAN-FAST.md, 2.2).  Floating point; the result is a number, not a proof.

This file is s1/py/mixdeg15.py of the efficiency study (5 December 2026) with one change: make_solver takes the number
of threads and the settings of the solver from its caller.

Why this is a valid bound.  The program of degree D has, on its certificate side, Gram matrices (one family per triple
type), root blocks, shares and pair polynomials.  Setting some of these variables to zero keeps a solution feasible
for the program of degree D: it is a certificate of degree D in which some matrices have zero rows.  So the value of
the restricted program is a lower bound (weaker than degree D, at least as strong as degree D - 2), the corrected bound
of tbx.evaluate applies to the padded solution unchanged, and so does the exact certificate maker (mkcert.py --sol).

What is restricted (d = D / 2).  Every pair type (a, b) gets a half-degree delta_ab in {d - 1, d} ("high" pairs: d).
  * a feature (b, i) of the root block F^a_k is kept iff i <= delta_ab - k   (the feature g always);
  * a triple type has the degree  D_tr = max over its three roots of (delta(root, e1) + delta(root, e2));
    its Gram blocks keep the monomials of degree <= D_tr // 2 (weight 1), (D_tr - 1) // 2 (weights 1 +- x) and
    (D_tr - 3) // 2 (weight det); its three shares keep the coefficients up to D_tr;
  * the pair polynomial H_ab keeps the coefficients up to the largest D_tr of a triple type that holds the pair;
  * the blocks of the minorant identity and of the two-point terms are kept whole.
Coefficient equations that no kept variable enters are dropped with their multipliers (their right-hand sides are 0).

Rules (which pairs are high):
    "none"            no pair: with D = 6 this is the program of degree 4 inside the model of degree 6; with D = 4 it
                      is the program of degree 2 with the two-point terms (the first try of the solves of degree 4)
    "all"             every pair: the program of degree D itself
    "inc:v"           every pair that contains the labelled point v (the first try of the solves of degree 6: v is
                      the point that the candidate adds or closes)
    "inc2:v_w"        every pair that contains the labelled point v or the labelled point w
    further rules of the study (edges, free, star, list): see s1/py/mixdeg15.py; not used by the campaign
A rule may end in "+g5": then every triple type has at least the degree D - 1.
"""
import json
import sys
import time

import numpy as np
import scipy.sparse as sp

import tb2
import tbx
import tby


class _Red:
    pass


def high_pairs(cfg, rule):
    sizes = list(cfg["class_sizes"])
    C = len(sizes)
    lab = [a for a in range(C) if sizes[a] == 1]
    free = [a for a in range(C) if sizes[a] > 1]
    pb = {tuple(sorted(map(int, k.split(",")))): v for k, v in cfg["pair_bounds"].items()}
    is_edge = lambda a, b: str(pb[(min(a, b), max(a, b))][0]) not in ("-1", "-1/1")
    nb = {a: [b for b in lab if b != a and is_edge(a, b)] for a in lab}
    allp = [(a, b) for a in range(C) for b in range(a, C) if a != b or sizes[a] >= 2]
    if rule == "none":
        return set()
    if rule == "all":
        return set(allp)
    H = set()
    if rule in ("edges", "edges+free"):
        H |= {(a, b) for a in lab for b in lab if a < b and is_edge(a, b)}
    if rule in ("free", "edges+free"):
        H |= {(min(a, f), max(a, f)) for f in free for a in range(C) if (a != f or sizes[f] >= 2)}
    if rule.startswith("star:") or rule.startswith("star2:"):
        v = int(rule.split(":")[1])
        S = [v] + nb[v]
        H |= {(min(a, b), max(a, b)) for a in S for b in S if a != b}
        if rule.startswith("star2:"):
            H |= {(min(a, f), max(a, f)) for f in free for a in S}
    if rule.startswith("inc:"):
        v = int(rule.split(":")[1])
        H |= {(min(v, b), max(v, b)) for b in range(C) if b != v}
    if rule.startswith("inc2:"):
        for v in map(int, rule.split(":")[1].split("_")):
            H |= {(min(v, b), max(v, b)) for b in range(C) if b != v}
    if rule.startswith("list:"):
        for x in rule[5:].split(","):
            a, b = map(int, x.split("-"))
            H.add((min(a, b), max(a, b)))
    return H


def restrict(m, H, dfloor=None):
    """Index sets of the kept variables and equations of the model m (degree D = 6 or 4) for the high pairs H; dfloor:
    the least degree of a triple type (default D - 2; D - 1 for the rules that end in +g5).  With D = 4 the low pairs
    have the half-degree 1 and the low triple types the degree 2."""
    assert m.D in (4, 6) and m.ngrid == 0
    d = m.d
    dfloor = 2 * (d - 1) if dfloor is None else dfloor
    delta = lambda a, b: d if (min(a, b), max(a, b)) in H else d - 1
    dtr = {}
    for tr in m.triples:
        a, b, c = tr
        dtr[tr] = max(dfloor, delta(a, b) + delta(a, c), delta(b, a) + delta(b, c), delta(c, a) + delta(c, b))
    keep_rows_of = {}
    for a in range(m.C):
        for k in range(d + 1):
            blk = m.Fblk[a][k]
            if blk is not None:
                keep_rows_of[blk["name"]] = [idx for idx, (bb, i) in enumerate(blk["feats"]) if bb == "g" or i <= delta(a, bb) - k]
    for tr in m.triples:
        Dt = dtr[tr]
        for bl in m.tinfo[tr]["blocks"]:
            kind = bl["kind"]
            if kind == "one":
                cap = Dt // 2
            elif kind[:2] in ("lo", "hi", "bp"):
                cap = (Dt - 1) // 2
            elif kind == "det":
                cap = (Dt - 3) // 2
            else:
                raise SystemExit(f"mixdeg15: block kind {kind} is not handled")
            keep_rows_of[bl["name"]] = [idx for idx, e in enumerate(bl["E"]) if int(sum(e)) <= cap]
    # PSD columns
    cols, blocks, off = [], [], 0
    for blk in m.psd:
        n = blk["n"]
        I = keep_rows_of.get(blk["name"], list(range(n)))
        if not I:
            continue
        I = np.asarray(I, dtype=np.int64)
        qi, pi = np.triu_indices(len(I))                 # (row, col) of the upper triangle, row-major
        pi, qi = qi, pi                                  # p <= q
        # the model stores the entry (p, q), p <= q, of a block at  off + q (q + 1) / 2 + p
        order = np.lexsort((pi, qi))                     # column-major order of the reduced block
        pi, qi = pi[order], qi[order]
        cols.append(blk["off"] + I[qi] * (I[qi] + 1) // 2 + I[pi])
        blocks.append(dict(name=blk["name"], n=len(I), off=off))
        off += len(I) * (len(I) + 1) // 2
    cols = np.concatenate(cols)
    # free columns
    fkeep = np.ones(m.nfree, dtype=bool)
    hmax = {}
    for tr in m.triples:
        a, b, c = tr
        for pa, pb_, third in ((a, b, c), (a, c, b), (b, c, a)):
            e = (pa, pb_)
            hmax[e] = max(hmax.get(e, 2 * (d - 1)), dtr[tr])
            sc = m.share_cols(pa, pb_, third)
            for j in range(m.D + 1):
                if sc[j] >= 0 and j > dtr[tr]:
                    fkeep[sc[j]] = False
    for (a, b) in m.edges:
        o, size = m.free[f"H_{a}_{b}"]
        for j in range(size):
            if j > hmax.get((a, b), m.D):
                fkeep[o + j] = False
    fcols = np.nonzero(fkeep)[0]
    BP = m.BP[:, cols]
    BF = m.BF[:, fcols]
    used = (np.asarray(abs(BP).sum(axis=1)).ravel() > 0) | (np.asarray(abs(BF).sum(axis=1)).ravel() > 0) | (m.rhs != 0)
    rows = np.nonzero(used)[0]
    assert np.all(m.rhs[~used] == 0)
    drop_obj = np.ones(m.npsd, dtype=bool)
    drop_obj[cols] = False
    assert np.all(m.cpsd[drop_obj] == 0) and np.all(m.cfree[~fkeep] == 0), "a dropped variable is in the objective"
    R = _Red()
    R.neq, R.nfree, R.npsd, R.ngrid = len(rows), len(fcols), int(off), 0
    R.BP, R.BF = BP[rows].tocsr(), BF[rows].tocsr()
    R.E, R.fgrid = sp.csr_matrix((0, R.nfree)), np.zeros(0)
    R.psd = blocks
    R.cfree, R.cpsd, R.rhs = m.cfree[fcols], m.cpsd[cols], m.rhs[rows]
    info = dict(high_pairs=len(H), triples=len(m.triples), triples_deg4=sum(1 for v in dtr.values() if v == m.D - 2),
                triples_deg5=sum(1 for v in dtr.values() if v == m.D - 1), triples_deg6=sum(1 for v in dtr.values() if v == m.D),
                equations_full=m.neq, equations_kept=R.neq, psd_scalar_full=m.npsd, psd_scalar_kept=R.npsd,
                free_full=m.nfree, free_kept=R.nfree)
    return R, rows, fcols, cols, info


def make_solver(rule, store, nthr=None, settings=()):
    """A replacement for tbx.solve_clarabel that solves the restricted program and returns a padded solution (the
    variables that the rule sets to zero are zero in it).  nthr: threads of the solver (default: what the caller of
    the returned function passes); settings: settings of the solver as tb2.solve takes them."""
    def solve(m, threads=1, tol=1e-9, max_iter=200, verbose=False):
        g5 = rule.endswith("+g5")
        H = high_pairs(m.cfg, rule[:-3] if g5 else rule)
        t0 = time.time()
        R, rows, fcols, cols, info = restrict(m, H, (m.D - 1) if g5 else None)
        info["restrict_s"] = round(time.time() - t0, 2)
        s = tb2.solve(R, nthr or threads, tol, max_iter, "auto", verbose, tuple(settings))
        out = dict(s)
        for key, n, idx in (("y", m.neq, rows), ("vfree", m.nfree, fcols), ("vpsd", m.npsd, cols), ("mom", m.npsd, cols)):
            full = np.zeros(n)
            full[idx] = s[key]
            out[key] = full
        store.update(info)
        return out
    return solve


def run(cfg, rule, threads=1, tol=1e-8, max_iter=200, D=6):
    """Record of the restricted solve of the cell of cfg (its key D is set to D: 6, or 4 for a restriction of the
    program of degree 4 to degree 2 on the low triple types)."""
    cfg = dict(cfg, D=D)
    cfg.setdefault("zonal", 12)
    cfg["minor_deg"] = max(int(cfg.get("minor_deg", 12)), int(cfg["zonal"]), 6)
    store = {}
    old = tbx.solve_clarabel
    tbx.solve_clarabel = make_solver(rule, store)
    try:
        rec, m, sol = tby.run(cfg, "clarabel", threads, tol, max_iter)
    finally:
        tbx.solve_clarabel = old
    rec["mixdeg"] = dict(rule=rule, **store)
    return rec, m, sol


if __name__ == "__main__":
    a = sys.argv[1:]
    tol, threads = 1e-8, 1
    for opt in ("--tol", "--threads"):
        if opt in a:
            q = a.index(opt)
            v = a[q + 1]
            del a[q:q + 2]
            if opt == "--tol":
                tol = float(v)
            else:
                threads = int(v)
    rec, m, sol = run(json.load(open(a[0])), a[1], threads, tol)
    keys = ("name", "status", "iterations", "minus_ref", "safe_minus_ref", "build_s", "solve_s", "maxrss_mb", "mixdeg")
    print(json.dumps({k: rec[k] for k in keys if k in rec}))
