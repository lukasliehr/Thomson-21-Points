"""Affine moment coordinates and reconstruction of ordinary check16 dual data."""

import os
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
for k in (
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[k] = "1"
sys.path[:0] = [str(ROOT / p) for p in ("camp/src-b", "camp/exact", "reduction")]
import enum16solve as es
import numpy as np
import scipy.linalg as LA
import scipy.sparse as sp
import tb2

es.THETA = "1/5"
es.TOP = "701/1000"


@lru_cache(None)
def coord(slo, shi, lo, hi, d):
    """Make chord moments dual to s*T_j(t) for j=0,...,d, then complete by QR."""
    p = 2 * d + 2
    xi = np.cos((np.arange(p) + 0.5) * np.pi / p)
    s = (slo + shi) / 2 + (shi - slo) / 2 * xi
    t = 1 - s * s / 2
    T = tb2.cheb(p - 1, xi) * (np.where(np.arange(p) == 0, 1.0, 2.0) / p)[:, None]
    F = T @ (s[None, :] * tb2.cheb(d, (2 * t - lo - hi) / (hi - lo))).T
    Q, R = LA.qr(F)
    assert np.linalg.cond(F) < 1e4
    W = Q.copy()
    W[:, : d + 1] = Q[:, : d + 1] @ np.linalg.inv(R[: d + 1, :].T)
    return W


@lru_cache(None)
def tri(n):
    j, i = np.tril_indices(n)
    return i, j, np.where(i == j, 1.0, np.sqrt(2.0))


def svec(a):
    i, j, k = tri(a.shape[-1])
    return (a[..., i, j] + a[..., j, i]) * (0.5 * k)


def mat(a, n):
    i, j, k = tri(n)
    M = np.empty(a.shape[:-1] + (n, n))
    M[..., i, j] = M[..., j, i] = a / k
    return M


def perms(a, b, c):
    T = (a, b, c)
    for p in permutations(range(3)):
        if tuple(T[i] for i in p) == T:
            yield tuple(2 - p[2 - i] for i in range(3))


@lru_cache(None)
def permidx(d, perm):
    E = tb2.mexps(d)
    ind = {e: i for i, e in enumerate(E)}
    return [ind[tuple(e[k] for k in perm)] for e in E]


class Forms:
    """Write y=y0+U*x, scale each cone by congruence, and identify shared columns."""

    def __init__(self, m):
        self.m = m
        D = m.D
        d = m.Dm
        nr = 2 * d + 2
        data = []
        rows = []
        cols = []
        y0 = np.zeros(m.neq)

        def link(row, col, coef):
            rows.append(row)
            cols.append(col)
            data.append(coef)

        def off(tag):
            return m.eq_by[tag]["off"]

        self.eid = {}
        self.local = []
        n = 0
        for a, b in m.edges:
            p = m.pairs(a, b)
            k = off(f"L_{a}_{b}")
            y0[k] = p
            l = off(f"M_{a}_{b}")
            Q = coord(*m.eq_by[f"M_{a}_{b}"]["sbox"], *m.bounds[(a, b)], d)
            y0[l : l + nr] = Q[:, 0] * p
            for i, j in zip(*np.where(abs(Q[:, 1:]) > 1e-14)):
                link(l + i, n + j, Q[i, j + 1] * p)
            self.eid[a, b] = n
            for i in range(D):
                link(k + i + 1, n + i, p)
            self.local.append(("minor", (a, b), list(range(n + d, n + nr - 1))))
            n += nr - 1
        self.tmap = {}
        for t in m.triples:
            a, b, c = t
            pairs = [(a, b), (a, c), (b, c)]
            tt = "_".join(map(str, t))
            k = off("T_" + tt)
            p = m.counts[t]
            perms0 = list(perms(*t))
            self.tmap[t] = perms0
            memo = {}
            for i, exp in enumerate(m.exps):
                ids = [j for j in range(3) if exp[j]]
                if len(ids) == 0:
                    y0[k + i] = p
                elif len(ids) == 1:
                    v = ids[0]
                    link(k + i, self.eid[pairs[v]] + exp[v] - 1, p)
                else:
                    rep = min(tuple(exp[l] for l in perm) for perm in perms0)
                    if rep not in memo:
                        memo[rep] = n
                        n += 1
                    link(k + i, memo[rep], p)
            self.local.append(("gram", t, list(memo.values())))
        self.U = sp.coo_matrix((data, (rows, cols)), shape=(m.neq, n)).tocsr()
        self.y0 = y0
        self.f0 = y0 @ m.rhs
        self.c = self.U.T @ m.rhs
        assert np.max(abs(m.BF.T @ self.y0 - m.cfree)) < 1e-11
        assert np.max(abs(m.BF.T @ self.U)) < 1e-11
        self.mult = np.ones(m.npsd)
        self.globalids = []
        self.by = defaultdict(list)
        self.ps = []
        for blk in m.psd:
            sz = blk["n"]
            i = blk["off"]
            ix = slice(i, i + sz * (sz + 1) // 2)
            bkind = blk["kind"]
            if bkind == "root":
                fac = np.array(
                    [
                        1 / m.N
                        if f == "g"
                        else 1 / np.sqrt(m.sizes[f] - (f == blk["root"]))
                        for f, _ in blk["feats"]
                    ]
                )
                iu, ju, _ = tri(sz)
                self.mult[ix] = fac[iu] * fac[ju] / m.sizes[blk["root"]]
                self.globalids.extend(range(ix.start, ix.stop))
            elif bkind == "zonal":
                self.globalids.extend(range(ix.start, ix.stop))
            elif bkind == "gram":
                self.mult[ix] = 1 / m.counts[blk["tr"]]
                self.by["gram", blk["tr"]].append(blk)
            elif bkind == "minor":
                self.mult[ix] = 1 / m.pairs(*blk["edge"])
                self.by["minor", blk["edge"]].append(blk)
            else:
                raise ValueError(blk)
            self.ps.append((sz, ix))
        self.A = (m.BP.T @ self.U).multiply(self.mult[:, None]).tocsr()
        self.A.data[abs(self.A.data) < 1e-12] = 0
        self.A.eliminate_zeros()
        self.A.sort_indices()
        self.b = (m.BP.T @ self.y0 - m.cpsd) * self.mult
        glob = self.A[self.globalids, :].tocoo()
        self.core = np.unique(glob.col)
        self.coreid = np.full(n, -1, dtype=int)
        self.coreid[self.core] = np.arange(len(self.core))
        self.n = n
        self.nu = sum(sz for sz, ix in self.ps)
        self.groups = {}
        for i, (sz, ix) in enumerate(self.ps):
            self.groups.setdefault(sz, []).append(ix.start)
        for sz, ids in self.groups.items():
            self.groups[sz] = np.array(ids)[:, None] + np.arange(sz * (sz + 1) // 2)

    def recons(self, z):
        """Undo scaling and average symmetric triples before restoring shares."""
        m = self.m
        z = np.asarray(z) * self.mult
        mats = m.mats(z)
        for tr in m.triples:
            if len(self.tmap[tr]) == 1:
                continue
            dic = {b["weight"]: b for b in self.by["gram", tr]}
            for w, blk in dic.items():
                T = np.zeros_like(mats[blk["name"]])
                for perm in self.tmap[tr]:
                    w1 = (
                        w if w in ["one", "det"] else w[:2] + str(perm.index(int(w[2])))
                    )
                    ids = permidx(blk["deg"], perm)
                    T += mats[dic[w1]["name"]][np.ix_(ids, ids)] / len(self.tmap[tr])
                z[blk["off"] : blk["off"] + T.shape[0] * (T.shape[0] + 1) // 2] = svec(
                    T
                )
        rr = m.BP @ z
        vfree = np.zeros(m.nfree)
        for tr in m.triples:
            tag = "_".join(map(str, tr))
            off = m.eq_by["T_" + tag]["off"]
            vfree[m.free["c_" + tag][0]] = -rr[off]
            a, b, c = tr
            for i, (p, q, r) in enumerate(((a, b, c), (a, c, b), (b, c, a))):
                cols = m.share_cols(p, q, r)
                for j in range(1, m.D + 1):
                    e = [0] * 3
                    e[i] = j
                    vfree[cols[j]] = rr[off + m.rowid[tuple(e)]]
        for a, b in m.edges:
            off = m.eq_by[f"L_{a}_{b}"]["off"]
            j = m.free[f"H_{a}_{b}"][0]
            vfree[j : j + m.D + 1] = rr[off : off + m.D + 1] - m.rhs[off : off + m.D + 1]
            for c, mc in m.avail(a, b):
                vfree[j + 1 : j + m.D + 1] += mc * vfree[m.share_cols(a, b, c)[1:]]
        residual = rr + m.BF @ vfree - m.rhs
        for a, b in m.edges:
            e = m.eq_by[f"M_{a}_{b}"]
            j = m.free[f"H_{a}_{b}"][0]
            fix = -residual[e["off"]] / np.mean(e["sbox"])
            vfree[j] += fix
            c, mc = m.avail(a, b)[-1]
            col = m.share_cols(a, b, c)[0]
            assert col >= 0
            vfree[col] += fix / mc
        r = rr + m.BF @ vfree
        for tr in m.triples:
            tag = "_".join(map(str, tr))
            off = m.eq_by["T_" + tag]["off"]
            vfree[m.free["c_" + tag][0]] -= r[off]
        return vfree, z
