"""Verify product intervals and convexity of the five remaining quadrilaterals."""

from pathlib import Path
from collections import Counter
import os, json, lzma, sys, time, itertools
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
if __package__:
    from . import reflex as dx
else:
    import reflex as dx
from coupled import verify as proof
from contacts import digest
from kernel import slot, pairs
from export import orient
from itertools import combinations


def cases(key):
    b = dx.read()
    if key == "diagonal":
        for (j, t, k), qs in sorted(dx.sets(b, dx.ranges).items()):
            yield j, t, k, dx.hull(dx.data[j][0], qs), "ring" + str(k)
    elif key == "angles":
        for (j, t, k), qs in sorted(dx.events(dx.limited(b)).items()):
            yield j, t, k, dx.hull(dx.data[j][0], qs), "angle-" + str(k)
    else:
        raise ValueError(key)


def pack(key):
    packet = []
    for j, t, k, c, name in cases(key):
        node = json.loads((here / f"build/{name}/case-{j}-{t}.json").read_text())
        d = dx.data[j][0]
        packet.append([j, t, k, d.row[:-1].decode(), digest(c) if c else None, node])
    (here / f"{key}.xz").write_bytes(
        lzma.compress(json.dumps(packet, separators=(",", ":")).encode(), preset=5)
    )


def replay(key):
    t0 = time.monotonic()
    jobs = []
    n = 0
    for (a, e, s, b, name), (j, t, k, row, h, node) in zip(
        cases(key), proof.load(here / f"{key}.xz"), strict=True
    ):
        assert (a, e, s) == (j, t, k)
        d = dx.data[j][0]
        assert d.row == row.encode() + b"\n" and (digest(b) if b else None) == h
        proof.descend(d, b, node, jobs)
        n += 1
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        report = team.map(proof.one, jobs, chunksize=1)
    assert all(v > 0 for v, *_ in report)
    print(
        "PASS",
        key,
        n,
        "trees,",
        len(report),
        "leaves",
        sorted(Counter(k for v, t, k in report).items()),
    )
    print("Minimum positive excess in trillionths", min(v for v, t, k in report) * 10**12 // 1)
    print("CPU %.2f wall %.2f" % (sum(t for v, t, k in report), time.monotonic() - t0))


def checks():
    assert 7915**2 * 792 < 521 * 10000**2 and 61**2 * 10**4 + 7915**2 < 10**8
    assert 791500 < 792000
    Q = []
    for e in dx.choices:
        q = tuple(sorted({i for g in dx.sides(e) for i in g} - set(e)))
        assert q in dx.choices and set(dx.sides(e)) == set(dx.sides(q)) <= dx.C
        if e < q:
            Q.append([e, q])
    assert len(Q) == 5 and set(itertools.chain(*Q)) == set(dx.choices)
    F = [f for f in combinations(range(21), 3) if set(combinations(f, 2)) <= dx.C]
    assert len(F) == 28
    original = set(map(tuple, dx.chart["edges"])) | {tuple(q[0]) for q in dx.chart["choices"]}
    g0 = orient(original, F[0])
    allcharts = []
    for bits in itertools.product(range(2), repeat=5):
        dset = {q[x] for q, x in zip(Q, bits, strict=True)}
        edges = dx.C | dset
        o = orient(edges, F[0])
        assert all(g0[f] == o[f] for f in F)
        for e in dset:
            (w,) = (p if e == q else q for p, q in Q if e in (p, q))
            assert all(tuple(sorted(e + (i,))) in o for i in w)
        allcharts.append(edges)
    rows = dx.limited(dx.read())
    for k, b in rows.items():
        r = dx.rec[k]
        T = set(map(tuple, dx.chart["edges"])) | {
            tuple(q[int(bit)]) for q, bit in zip(dx.chart["choices"], r["word"], strict=True)
        }
        assert T in allcharts
        for e in dx.choices:
            lo, hi = b[slot(*e)]
            assert 0 <= lo < hi <= 741000 and (e in T or hi <= 545743)
            assert all(b[slot(*s)][0] >= 521000 for s in dx.sides(e))
    print("PASS 63 rows, five quadrilaterals, 32 consistent choices of diagonals")
    return dict(
        choices=Q,
        common_faces=[g0[f] for f in F],
        edges=sorted(original),
        faces=[g0[f] for f in sorted(g0)],
        rows=[[j, i, b] for (j, i), b in rows.items()],
    )


if __name__ == "__main__":
    proof.begin()
    for key in ["diagonal", "angles"]:
        if "--pack" in sys.argv:
            pack(key)
        replay(key)
    out = json.dumps(checks(), separators=(",", ":")) + "\n"
    f = here / "corners.json"
    if "--save" in sys.argv:
        f.write_text(out)
    else:
        assert f.read_text() == out
