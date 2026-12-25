"""Remove duplicate placements of the exterior trigger within one assignment."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from strict import front as f
from core.states import slot, pairs, ta
from collections import Counter


def stabilizer(key):
    j, i, k = key
    r = ta.rec[j, i]
    P = r["to_record"]
    T, G, R, marks = f.graphs(r)
    b = f.sub[key]
    d = ta.data[j][0]
    cols = [slot(P[x], P[y]) for x, y in pairs]
    out = []
    for h in ta.groups:
        sigma = [cols[slot(h[x], h[y])] for x, y in pairs]
        if not any(all(g[t] == w for t, w in zip(cols, sigma, strict=True)) for g in d.perms):
            continue
        if f.ex.pull(b, h) != b:
            continue
        assert all({f.ex.move(e, h) for e in z} == set(z) for z in [T, G, R, ta.C, f.D1, *f.orbits])
        assert all(marks[f.ex.move(e, h)] == f.ex.move(v, h) for e, v in marks.items())
        out.append(h)
    assert list(range(21)) in out
    assert all([h[v] for v in g] in out for h in out for g in out)
    return out


def cover():
    S = {k: stabilizer(k) for k in f.sub}
    print("Stabilizer orders and multiplicities", sorted(Counter(map(len, S.values())).items()))

    def images(k, s):
        return sorted(ta.groups.index([h[v] for v in ta.groups[s]]) for h in S[k])

    def low(k, h):
        return sorted({f.D1.index(f.ex.move(f.D1[h], g)) for g in S[k]})

    small = []
    for j, i, k, h in sorted(f.possible):
        a = j, i, k
        q = low(a, h)
        assert all((*a, t) in f.possible for t in q)
        if h == q[0]:
            small.append([*a, h])
    print("PASS D1 choices before pivot placement", len(f.possible), "to", len(small))
    out = []
    for n in range(2):
        for part in f.parts:
            keep = []
            total = 0
            for key in f.sub:
                for s in range(8):
                    row = f.query(n, part, (*key, s))
                    if row is None:
                        continue
                    total += 1
                    h = images(key, s)[0]
                    if s == h:
                        keep.append([*key, s])
                        continue
                    alt = f.query(n, part, (*key, h))
                    assert alt is not None
                    assert set(row) == set(alt)
                    for name, v in row.items():
                        if name not in (
                            "row",
                            "to_record",
                            "force33_to_event",
                            "force33_intervals",
                        ):
                            if name == "strictly_larger":
                                assert sorted(alt[name]) == sorted(v)
                            else:
                                assert alt[name] == v
            print("PASS branch", n, part, "placements", total, "to", len(keep))
            out.append(dict(branch=n, part=part, rows=keep))
    return dict(possible_before_pivot=small, placements=out)


if __name__ == "__main__":
    f.inverse.save(f.here / "orbits.json", cover())
