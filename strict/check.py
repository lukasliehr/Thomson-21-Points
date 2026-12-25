"""Exact domain coverage with either the previous verifier or the degree-eleven verifier."""

from pathlib import Path
import sys, time, json, lzma, os, math
from collections import Counter
import multiprocessing as mp
from fractions import Fraction

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
if __package__:
    from . import high
else:
    import high
from core import states as st
from core.states import proof, ta
import branches
from contacts import digest

if not __debug__:
    raise SystemExit("Assertions required")
old = json.loads((tree / "flux/live.json").read_text())
initial = {(int(j), i) for j, items in old["surviving_indices"].items() for i in items}


def children(j, i, key=""):
    a = tree / f"flux/build/return/{j}.{i}" / ("r" + key)
    b = here / "build" / ("live%d.%d.%s" % (j, i, key))
    c = here / "build/redo" / b.name
    f = here / "build/finish" / f"{j}.{i}.{key}"
    for s in [c, b, f, a]:
        if not s.exists():
            continue
        n = json.loads(s.read_text())
        if n[0] == "B" and len(n) == 3:
            n.extend([children(j, i, key + k) for k in "01"])
        return n
    raise FileNotFoundError((j, i, key))


def pack(keys, src):
    roots = st.original()
    packet = []
    for j, i in sorted(keys):
        d = ta.data[j][0]
        packet.append([j, i, d.row.decode().rstrip(), digest(roots[j, i]), children(j, i)])
    src.write_bytes(lzma.compress(json.dumps(packet, separators=(",", ":")).encode(), preset=2))


def visit(d, b, n, work):
    assert isinstance(n, list) and n
    if b is None:
        assert n == ["E"]
        return
    if n[0] == "B":
        _, t, q, L, R = n
        b1, b2 = branches.children(d, b, t, q)
        visit(d, b1, L, work)
        visit(d, b2, R, work)
    elif n[0] == "P":
        _, dep, tol, x = n
        assert type(tol) in (float, int) and math.isfinite(tol)
        work.append(("P", d.j, b, x, dep, tol))
    else:
        tmp = []
        proof.descend(d, b, n, tmp)
        assert len(tmp) == 1
        work.append(("base", tmp[0]))


def price(job):
    if job[0] == "base":
        return proof.one(job[1])
    start = time.process_time()
    _, j, b, v, dep, tol = job
    score, report = high.score(proof.data[j][0], b, v, dep, tol)
    assert math.isfinite(score)
    return (
        Fraction.from_float(score),
        time.process_time() - start,
        "lift11" if len(v) > 1391 + high.extra else "high11",
    )


def validate(src):
    proof.begin()
    high.init()
    roots = st.original()
    start = time.monotonic()
    work = []
    labels = []
    seen = set()
    for j, i, row, h, n in proof.load(src):
        assert type(j) == type(i) == int and (j, i) in initial and (j, i) not in seen
        d = proof.data[j][0]
        b = roots[j, i]
        assert row.encode() + b"\n" == d.row and digest(b) == h
        seen.add((j, i))
        a = len(work)
        visit(d, b, n, work)
        assert len(work) > a
        labels.extend([(j, i)] * (len(work) - a))
    out = []
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as pool:
        for i, r in enumerate(pool.imap(price, work, chunksize=1)):
            assert r[0] > 0, (i, labels[i], r)
            out.append(r)
    for k in sorted(seen):
        rows = [r for l, r in zip(labels, out, strict=True) if l == k]
        print(
            "PASS",
            k,
            len(rows),
            sorted(Counter(r[-1] for r in rows).items()),
            "positive excess in trillionths",
            min(r[0] for r in rows) * 10**12 // 1,
        )
    print(
        "PASS",
        len(work),
        "strict bounds in",
        len(seen),
        "complete assignments, CPU %.2f wall %.2f"
        % (sum(r[1] for r in out), time.monotonic() - start),
    )
    return seen


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack([tuple(map(int, v.split("."))) for v in sys.argv[2:]], here / "strict.xz")
    assert validate(here / "strict.xz") == {(3, 155), (8, 70)}
