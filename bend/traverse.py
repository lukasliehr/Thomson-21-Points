"""Continue the original depth-14 cover of the 58-contact double crossings."""

if __package__:
    from . import law
else:
    import law
import json, lzma, sys, time, os
from collections import Counter
import multiprocessing as mp
from core.states import ta
from strict import maps
from contacts import digest

here = law.here
prev = law.prev


def incoming():
    roots = prev.st.original()
    src = law.proof.load(prev.here / "maps.xz")
    for i, (l, h, node, _) in zip([71, 72], src, strict=True):
        assert l == i and digest(roots[8, i]) == h
        opened = {}
        maps.walk(ta.data[8][0], roots[8, i], node, "", [], opened, {})
        assert len(opened) == (21 if i == 71 else 19)
        for k, b in sorted(opened.items()):
            yield i, k, b


def collect(i, k):
    n = f"8.{i}.{k}"
    for mode in ["seal", "bolt", "fix"]:
        for p in sorted((here / "build" / mode).glob(n + ".*")):
            if not p.name.endswith(".npz"):
                return json.loads(p.read_text())
    for p in [
        here / "build/split" / n,
        here / "build/charge" / n,
        prev.here / "build" / ("live" + n),
        prev.tree / f"flux/build/return/8.{i}/r{k}",
    ]:
        if not p.exists():
            continue
        row = json.loads(p.read_text())
        if row[0] == "B" and len(row) == 3:
            row.extend([collect(i, k + s) for s in "01"])
        return row
    raise FileNotFoundError(n)


def encode():
    out = [[i, k, digest(b), collect(i, k)] for i, k, b in incoming()]
    (here / "cross58.xz").write_bytes(
        lzma.compress(json.dumps(out, separators=(",", ":")).encode(), preset=2)
    )


def process(work, gids):
    start = time.monotonic()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        report = team.map(law.price, work, chunksize=1)
    errors = [
        (k, g, float(v)) for k, (g, (v, t)) in enumerate(zip(gids, report, strict=True)) if v <= 0
    ]
    assert not errors, errors[:25]
    for g in sorted(set(gids)):
        a = [s for r, s in zip(gids, report, strict=True) if g == r]
        print(
            "PASS",
            g,
            len(a),
            sorted(Counter(t for v, t in a).items()),
            "positive excess in trillionths",
            min(v for v, t in a) * 10**12 // 1,
        )
    print("PASS", len(report), "comparisons in %.2fs" % (time.monotonic() - start))


def run():
    law.begin()
    d = ta.data[8][0]
    w = []
    gids = []
    rows = law.proof.load(here / "cross58.xz")
    for (i, k, b), (j, p, h, n) in zip(incoming(), rows, strict=True):
        assert (i, k, digest(b)) == (j, p, h)
        z = len(w)
        law.visit(d, b, n, w)
        gids.extend([(8, i)] * (len(w) - z))
    process(w, gids)
    print("PASS all 40 remaining boxes in 8/71 and 8/72")


if __name__ == "__main__":
    if "--pack" in sys.argv:
        encode()
    run()
