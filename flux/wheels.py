"""Common arcs in a projected hull under lower bounds on A and B."""

from pathlib import Path
import sys, json, lzma
from collections import Counter
import ctypes as ct
import numpy as np

if __package__:
    from . import sums
else:
    import sums
from core import states as st
from core import tasks as ta
from contacts import digest
from kernel import slot, pairs
import kernel

here = sums.here
tree = sums.tree
N = 10**6


def tasks(rho, selector=None):
    raw = st.original()
    atlas = json.loads((tree / "frame/atlas.json").read_text())
    out = {}
    for row in atlas["rows"]:
        j, i = row["case"], row["index"]
        p = ta.rec[j, i]["to_record"]
        slots = [slot(p[x], p[y]) for x, y in pairs]
        d = ta.data[j][0]
        for (x, y), f, key in row["possible_omissions"]:
            e = (x, y)
            k = next(k for k in range(5, 9) if e in ta.orbits[k])
            t = slot(p[x], p[y])
            u, a = min((g[t], n) for n, g in enumerate(d.perms))
            assert u == key
            g = d.perms[a]
            c = [None] * 210
            for z, w in enumerate(raw[j, i]):
                c[g[z]] = w.copy()
            if rho is not None:
                for v, m in [(5, 648000 - 5000 * rho), (7, 619000 - 8000 * rho)]:
                    for side in ta.orbits[v]:
                        h = g[slots[slot(*side)]]
                        c[h][0] = max(c[h][0], m)
            s, q, sides = d.hinges[d.edges.index(u)]
            assert s == u and q == g[slots[slot(*f)]]
            c[u][1] = min(c[u][1], 449800)
            c[q][0] = max(c[q][0], 426800)
            for w in sides:
                c[w][0] = max(c[w][0], 523000)
            if any(l >= h for l, h in c):
                continue
            val = 0 if selector is None else selector(j, u, k, i, e)
            out.setdefault((j, u, k, val), []).append((i, e, a, c))
    return out


def price(j, t):
    d = ta.data[j][0]
    _, q, sides = d.hinges[d.edges.index(t)]
    assert len(set(sides)) == 4
    p = np.zeros(211, dtype=np.int32)
    p[list(sides)] = -100
    p[210] = 284
    return p


def charge(j, t, b, z, w, high):
    assert type(w) == int and 0 <= w <= 2**24 // 284
    add = price(j, t) * w
    (kernel.fine if high else kernel.lib).price(add.ctypes.data)
    return ta.data[j][0].score(b, z, 85, high)


def constants():
    from fractions import Fraction as Q

    D = Q(".15147")
    assert Q("2.88") - 2 * D * D * (1 - Q(".4268")) - 2 * D * D * (Q(".7915") - Q(".523")) > Q(
        "2.84"
    )
    print("PASS four-side sum > 2.84")


def cases(rho):
    def group(j, t, k, i, e):
        return i + 1 if (j, t, k) == (8, 204, 8) else 0

    for (j, t, k, r), qs in sorted(tasks(rho, group).items()):
        d = ta.data[j][0]
        b = ta.hull(d, qs)
        assert k in [6, 8] and b
        yield [j, t, k, r], b, len(qs)


def pack(rho):
    rows = []
    for key, b, n in cases(rho):
        src = here / "build" / ("fan" + str(rho)) / (".".join(map(str, key)))
        rows.append([key, digest(b), json.loads(src.read_text())])
    (here / "wheels.xz").write_bytes(
        lzma.compress(json.dumps(rows, separators=(",", ":")).encode())
    )


def verify(rho):
    constants()
    sums.init()
    rows = json.loads(lzma.decompress((here / "wheels.xz").read_bytes()))
    margins = []
    count = 0
    for (key, b, n), (k, h, (tag, w, v)) in zip(cases(rho), rows, strict=True):
        assert key == k and h == digest(b) and tag in ("L", "H")
        assert len(v) == 1391 and v[991] > 0 and all(type(z) == int and abs(z) <= 2**24 for z in v)
        j, t, _, _ = key
        s = charge(j, t, b, np.array(v, "i4"), w, tag == "H")
        assert s > 0
        count += n
        margins.append((s * 10**12) // (v[991] * 2**28))
        print("PASS", key, "placements", n, "excess in trillionths", margins[-1])
    print(
        "PASS 52 hull edges when B >= .603 and A >= .638",
        count,
        "placements",
        len(margins),
        "comparisons",
    )


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack(2)
    verify(2)
