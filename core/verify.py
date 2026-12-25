"""Replay pooled outer-edge inequalities. No numerical fitting enters this script."""

from pathlib import Path
import sys, lzma, json, os, time
from collections import Counter
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
if __package__:
    from . import tasks as ta
else:
    import tasks as ta
from coupled import verify as proof
from contacts import digest
from kernel import pairs, slot

caps = [545000, 537000, 540000, 521000, 516000]


def plan():
    main = ta.targets(caps, False)
    allcases = ta.targets(caps)
    assert set(main) == set(allcases)
    for (j, t), qs in sorted(allcases.items()):
        mode = "med"
        if (j, t) == (3, 97):
            mode = "finish1501000"
            qs = ta.targets([501000] * 5)[j, t]
        if j == 8 and t in [45, 62]:
            mode = "finish0537000" if t == 45 else "finish0516000"
            qs = main[j, t]
        d = ta.data[j][0]
        yield j, t, "base", mode, ta.hull(d, qs)
    for t, q in [(45, 455000), (62, 450000)]:
        yield 8, t, "other", "finish1" + str(q), ta.hull(ta.data[8][0], ta.targets([q] * 5)[8, t])


def check(src):
    proof.begin()
    jobs = []
    names = set()
    rows = proof.load(src)
    steps = list(plan())
    assert len(steps) == len(rows)
    now = time.monotonic()
    for (j, t, kind, mode, b), (u, v, k, record, h, node) in zip(steps, rows, strict=True):
        assert (u, v, k) == (j, t, kind) and (u, v, k) not in names
        names.add((u, v, k))
        d = ta.data[j][0]
        assert d.row == record.encode() + b"\n" and digest(b) == h
        proof.descend(d, b, node, jobs)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        report = team.map(proof.one, jobs, chunksize=1)
    assert all(v > 0 for v, *_ in report)
    print(
        "PASS",
        len(rows),
        "pooled trees,",
        len(report),
        "leaves",
        sorted(Counter(k for v, t, k in report).items()),
    )
    print("Minimum positive excess in trillionths", min(v for v, t, k in report) * 10**12 // 1)
    print("CPU %.2f wall %.2f" % (sum(t for v, t, k in report), time.monotonic() - now))
    return steps


def limits():
    allb = {}
    for j, i, d, r, slots, perm in ta.records():
        b = allb.setdefault((j, i), [z.copy() for z in r["intervals"]])
        for k, O in enumerate(ta.orbits[:5]):
            for x, y in O:
                p = slot(perm[x], perm[y])
                t = min(g[slots[p]] for g in d.perms)
                h = caps[k]
                if (j, t) == (3, 97):
                    h = 501000
                if j == 8 and t in (45, 62) and perm != list(range(21)):
                    h = 455000 if t == 45 else 450000
                b[p][0] = max(h, b[p][0])
    for (j, i), b in allb.items():
        d = ta.data[j][0]
        r = ta.rec[j, i]
        P = r["to_record"]
        slots = [slot(P[x], P[y]) for x, y in pairs]
        c = [None] * 210
        for s, z in zip(slots, b, strict=True):
            c[s] = z
        assert d.refine(c)
        assert all(440000 <= b[slot(*e)][0] < b[slot(*e)][1] for e in ta.C)
    for k, O in enumerate(ta.orbits[:5]):
        B = [allb[j, i][slot(*e)][0] for j, i in allb for e in O]
        print("Orbit", O[0], len(O), "primary lower endpoints", sorted(Counter(B).items()))
    return allb


def save(f, data):
    text = json.dumps(data, separators=(",", ":")) + "\n"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text


def main():
    check(here / "outer.xz")
    b = limits()
    save(here / "outer.json", [[j, i, c] for (j, i), c in b.items()])


if __name__ == "__main__":
    main()
