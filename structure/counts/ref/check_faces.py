"""Radial approximants and stationarity coefficients for contact statistics."""

from pathlib import Path
import sys
import json
from check_cross import eval_cheb, positive, sqrt_outer
from check_stats import Counts, X, Y, Z, one, Q, leg, cheb, gram, test_box, TARGET

BOX = [(Q(-1), Q(3, 10)), (Q(3, 10), Q(717, 1000))]


class Face(Counts):
    def __init__(self, path):
        super().__init__(path)
        data = json.loads(Path(path).read_text())
        d = 2 ** data["scale"]

        def frac(v):
            return Q(v, d)

        self.st = [list(map(frac, v)) for v in data["st"]]
        assert len(self.st) == 2 and max(map(len, self.st)) <= 24
        self.factors = {}
        for name, M in data["factors"].items():
            assert (
                name in ["0min", "1min", "0max", "1max", "1common"] and 0 < len(M) <= 13
            )
            self.factors[name] = gram(M, len(M), d)
        self.U = []
        for i, (lo, hi) in enumerate(BOX):
            rec = data["approx"][i]
            h = list(map(frac, rec["h"]))
            q = list(map(frac, rec["q"]))
            ep = frac(rec["ep"])
            er = frac(rec["er"])
            assert ep >= 0 and er >= 0 and len(h) <= 25 and len(q) <= 24
            self.U.append((h, q, ep, er))
            left = sqrt_outer(2 - 2 * hi, False)
            right = sqrt_outer(2 - 2 * lo, True)
            w = 1 - X**2 * Q(1, 2)
            z = (2 * w - hi - lo) * Q(1) / (hi - lo)
            R = 1 + (1 + w) * eval_cheb(z, self.st[i])
            H = eval_cheb(z, h)
            G = eval_cheb(z, q)
            n = positive(R - X * (H - ep), left, right)
            n += positive(1 - X**3 * (G - er), left, right)
            n += positive(X**3 * (G + er) - 1, left, right)
            print("radial checks", i, n, flush=True)

