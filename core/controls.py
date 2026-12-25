"""Small independent checks on the two branches and the new contact chart."""

from exterior import *
from stability.verify import A, Z as center, P as trial
from gate.screen import scores


def project(G):
    def lo(a):
        return int((a * 10**6).lower().floor().unique_fmpz())

    return [[lo(G[e]), -lo(-G[e])] for e in pairs]


def check():
    table = json.loads((here / "exterior.json").read_text())
    for G in [center, trial]:
        b = project(G)
        for e, m in M.items():
            assert b[slot(*e)][0] >= m
        for e in R:
            assert restrict(b, e) is None
        assert "gram" in scores(b)
    print("PASS both centers satisfy the 16 floors and are outside both strict event boxes")
    A = table["envelope"]
    rows = list(expanded())
    for e in R:
        event = branch(A, e, "all")
        assert len(event["inequalities"]) == 15
        for a, b, w1, w2, r in event["inequalities"]:
            f = (a, b)
            assert w1 == M[e] - L[e] and w2 == M[f] - L[f]
            assert w1 * M[f] - w2 * M[e] == r == w1 * L[f] - w2 * L[e]
        close = restrict(A, e, "near")
        assert all(close[slot(*f)][0] >= L[f] for f in M)
        n = Counter()
        for key, p, g, t, b in rows:
            assert len(g) >= 54 and len(t) == 57 and sorted(p) == list(range(21))
            for band in ["all", "near", "far"]:
                out = restrict(b, e, band)
                if out is None:
                    continue
                n[band] += 1
                assert all(
                    l <= x < y <= h for (l, h), (x, y) in zip(event["intervals"], out, strict=True)
                )
                assert all((u in g) == (v[0] >= 440000) for u, v in zip(pairs, out, strict=True))
                assert all(440000 <= out[slot(*u)][0] for u in C)
                a, h = out[slot(*e)]
                assert h <= M[e] and (band != "near" or a >= L[e]) and (band != "far" or h <= L[e])
        print("PASS branch", e, "projection counts", sorted(n.items()))
    print("PASS normalizations, near bands, strict cuts and contact statuses")


if __name__ == "__main__":
    check()
