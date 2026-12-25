"""Independent checks for the updated geometric event export."""

from pathlib import Path
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bend import frontier as f
from core.states import slot, ta
from strict import orbits


def check():
    src = json.loads((f.wd / "live.json").read_text())
    for k in f.removed:
        try:
            f.query(0, "outer", (*k, 0, 0))
        except ValueError:
            pass
        else:
            raise AssertionError(k)
    count = 0
    S = {k: orbits.stabilizer((*k, 0)) for k in sorted(f.live)}
    for tab in src["placements"]:
        n, part = tab["branch"], tab["part"]
        keys = set(map(tuple, tab["rows"]))
        seen = set()
        for j, i in sorted(f.live):
            for m, p in enumerate(ta.groups):
                k = j, i, 0, m
                r = f.query(n, part, k)
                if r is None:
                    continue
                idx = min(ta.groups.index([g[v] for v in p]) for g in S[j, i])
                canonical = j, i, 0, idx
                assert canonical in keys
                seen.add(canonical)
                v = f.query(n, part, canonical)
                for name in [
                    "contacts",
                    "intervals",
                    "original_triangulation",
                    "inequalities",
                    "input31_bounds",
                    "crossing",
                ]:
                    assert r.get(name) == v.get(name)
                b = r["intervals"]
                C = set(r["genuine_hull_edges"])
                assert ta.C <= C <= set(r["contacts"])
                assert 54 <= r["total_genuine_contacts_at_least"] <= len(r["contacts"])
                if len(r["contacts"]) == 58:
                    assert r["total_genuine_contacts_at_least"] >= 55
                    assert f.old.move([(1, 5)], p)[0] in C
                for a in r["ring_options"]:
                    z = a["hull_to_event"]
                    assert z in ta.groups and {f.old.ex.move(e, z) for e in f.H} <= C | set(
                        a["genuine"]
                    )
                    assert len(C | set(a["genuine"])) >= r["total_genuine_contacts_at_least"]
                    for flip in a["omissions"]:
                        assert flip["missing"] not in C
                        assert flip["replacing"] not in r["contacts"]
                        assert set(flip["sides"]) <= set(r["contacts"])
                if "crossing" in r:
                    y = r["crossing"]
                    e, u = y["retained"], y["omitted"]
                    assert e in r["original_triangulation"] and u not in r["original_triangulation"]
                    assert b[slot(*e)][1] <= 500000 and b[slot(*u)][1] <= 470000
                    assert not set([e, u]) & C
                count += 1
        assert seen == keys
    print(
        "PASS all",
        count,
        "nonempty placements, symmetry coverage, 54-edge charts and strict product caps",
    )


if __name__ == "__main__":
    check()
