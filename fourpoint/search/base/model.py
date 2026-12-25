"""Construct the campaign relaxation with a cache for repeated local matrices."""

import itertools
from typing import ClassVar

from forms import es, np, sp, tb2

# isort: split
# The import above sets up the local campaign paths.
import tby


class QuickModel(tby.ModelY):
    cache: ClassVar[dict] = {}

    def _build(self):
        D = self.D
        if self.cfg.get("level_two", False):
            self.D = D = 2
            self.d = 1
            self.use_det = False
            self.exps = tb2.mexps(D)
            self.rowid = -np.ones((D + 1, D + 1, D + 1), dtype=np.int64)
            for i, e in enumerate(self.exps):
                self.rowid[e] = i
            M = D + 1
            self.xs = np.cos((np.arange(M) + 0.5) * np.pi / M)
            t = (
                tb2.cheb(D, self.xs)
                * (np.where(np.arange(M) == 0, 1.0, 2.0) / M)[:, None]
            )
            self.P1 = t
            self.P3 = np.array(
                [
                    np.einsum("a,b,c->abc", t[i], t[j], t[k]).ravel()
                    for i, j, k in self.exps
                ]
            )
            G = np.array(list(itertools.product(range(M), repeat=3)))
            self.X3 = [self.xs[G[:, q]] for q in range(3)]
        super()._build()

    def _gram(self, off, blk, terms, E):
        key = (self.D, blk["deg"], tuple(terms.items()))
        c = self.cache
        if key not in c:
            old = self.Bp
            self.Bp = ([], [], [])
            super()._gram(0, dict(blk, off=0), terms, E)
            row, col, data = [np.concatenate(q) for q in self.Bp]
            self.Bp = old
            s = sp.coo_matrix((data, (row, col))).tocsr()
            s.eliminate_zeros()
            s = s.tocoo()
            if len(c) > 512:
                c.clear()
            c[key] = (s.row.astype(np.int64), s.col.astype(np.int64), s.data)
        r, k, v = c[key]
        self._add(self.Bp, off + r, blk["off"] + k, v)


def make(key, d, cfg=None, L=12):
    if d not in (2, 4, 6, 8, 10, 12):
        raise ValueError("use even degrees 2 through 12")
    cfg = es.make_cfg(key, max(d, 4), L) if cfg is None else dict(cfg, D=max(d, 4))
    # The legacy constructor requires even D >= 4. Rebuild all degree-dependent
    # arrays before _build for the D2 restriction. Replay checks the resulting
    # polynomial, independent of how it was found.
    cfg["level_two"] = d == 2
    return cfg, QuickModel(cfg)
