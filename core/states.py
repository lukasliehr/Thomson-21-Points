"""Transport the new conclusions to the original assignment labels."""

import sys, json, time, os
from pathlib import Path
from collections import Counter
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import tasks as ta
from coupled import verify as proof
from kernel import slot, pairs
import branches
from contacts import digest

sys.path.insert(0, str(tree / "necessary"))
import bands
from switches import graphs


def latest():
    boxes = {(j, i): b for j, i, b in json.loads((here / "corners.json").read_text())["rows"]}
    assert set(boxes) == set(ta.rec)
    for (j, i), b in boxes.items():
        d = ta.data[j][0]
        r = ta.rec[j, i]
        P = r["to_record"]
        slots = [slot(P[x], P[y]) for x, y in pairs]
        T, G, R, marks = graphs(r)
        for e in marks:
            key, _ = bands.transport(r, [e])
            tab = bands.retained if e in T else bands.omitted
            p = slot(*e)
            b[p][1] = min(b[p][1], tab[key] * 1000)
        for e in bands.A:
            key, _ = bands.transport(r, [e])
            if key in bands.floors:
                p = slot(*e)
                b[p][0] = max(b[p][0], bands.floors[key] * 1000)
        c = [None] * 210
        for s, z in zip(slots, b, strict=True):
            c[s] = z
        assert d.refine(c)
    return boxes


def original():
    result = {}
    for (j, i), b in latest().items():
        P = ta.rec[j, i]["to_record"]
        c = [None] * 210
        for (u, v), z in zip(pairs, b, strict=True):
            c[slot(P[u], P[v])] = z
        result[j, i] = c
    return result


def tighten(d, b, y):
    if b is None:
        return
    q = [[max(a, l), min(h, u)] for (a, h), (l, u) in zip(b, y, strict=True)]
    return q if all(a < h for a, h in q) and d.refine(q) else None


def leaves():
    root = original()
    seen = set()
    for j, i, S, record, h, t in proof.load(tree / "coupled/signed.xz"):
        if (j, i) not in root:
            continue
        d, s, b = proof.start(j, i)
        assert s == S and record.encode() + b"\n" == d.row and h == digest(proof.data[j][1])
        assert (j, i) not in seen
        seen.add((j, i))

        def walk(v, c, key):
            if not c:
                assert v == ["E"]
                return
            if v[0] == "B":
                a, u = branches.children(d, c, v[1], v[2])
                yield from walk(v[3], a, key + "0")
                yield from walk(v[4], u, key + "1")
                return
            yield j, i, key, c, v, root[j, i]

        yield from walk(t, b, "")
    assert seen == set(root)


def checked(j, b, t):
    jobs = []
    proof.descend(proof.data[j][0], b, t, jobs)
    assert len(jobs) == 1
    return proof.one(jobs[0])[0]


def measure(job):
    j, i, key, c, v, r = job
    b = tighten(proof.data[j][0], c, r)
    if not b:
        return (j, i, key, 1.0)
    return (j, i, key, float(checked(j, b, v)))


if __name__ == "__main__":
    proof.begin()
    t0 = time.monotonic()
    work = list(leaves())
    print("work", len(work), time.monotonic() - t0, flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        report = team.map(measure, work, chunksize=1)
    report.sort(key=lambda r: r[-1])
    print(
        "costs",
        len(report),
        Counter(int(min(0, r[-1]) * 1000) for r in report),
        time.monotonic() - t0,
    )
    print(report[:8])
    (here / "build/values.json").write_text(json.dumps(report))
