"""Replay any improvements to the signed bound without relabelling a leaf."""

if __package__:
    from . import check as pro
else:
    import check as pro
import sys, os, json, lzma
from collections import Counter
import multiprocessing as mp, time
from core import states as st
from core.states import proof, ta
from fractions import Fraction as Q
import branches

here = pro.here
tree = pro.tree


def live():
    return pro.initial - {(3, 155), (8, 70)}


def tasks():
    mods = {(j, i, k): t for j, i, k, t in proof.load(tree / "core/delta.xz")}
    for j, i, path, b, x, r in st.leaves():
        if (j, i) not in live():
            continue
        d = ta.data[j][0]
        c = st.tighten(d, b, r)
        if c is None:
            continue
        n = mods.get((j, i, path), x)

        def walk(v, q, s):
            if v is None:
                assert q == ["E"]
                return
            if q[0] == "B":
                a, u = branches.children(d, v, q[1], q[2])
                yield from walk(a, q[3], s + "0")
                yield from walk(u, q[4], s + "1")
                return
            yield j, i, path + "-" + s, v, q

        yield from walk(c, n, "")


def prep(k):
    j, i, path, b, node = k
    tmp = []
    pro.visit(ta.data[j][0], b, node, tmp)
    assert len(tmp) == 1
    return tmp[0]


def init():
    proof.begin()
    pro.high.init()


def old():
    init()
    plan = list(tasks())
    t0 = time.monotonic()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        out = team.map(pro.price, map(prep, plan), chunksize=1)
    scores = [[j, i, k, float(v)] for (j, i, k, b, q), (v, t, m) in zip(plan, out, strict=True)]
    print(
        "initial", len(out), min(v for *_, v in scores), round(time.monotonic() - t0, 2), flush=True
    )
    print(
        [
            (d, sum(v < d for *_, v in scores))
            for d in [-0.0115, -0.011, -0.01065, -0.0105, -0.01, -0.00964]
        ]
    )
    (here / "build/values.json").write_text(json.dumps(scores))


def pack():
    choices = {}
    for path in ["improve", "later", "last"]:
        for f in (here / "build" / path).glob("*.json"):
            j, i, k = f.stem.split(".")
            key = int(j), int(i), k
            v, n = json.loads(f.read_text())
            if n and (key not in choices or v > choices[key][0]):
                choices[key] = v, n
    data = [[*k, choices[k][1]] for k in sorted(choices)]
    print("Substitutions", len(data), flush=True)
    (here / "update.xz").write_bytes(
        lzma.compress(json.dumps(data, separators=(",", ":")).encode(), preset=2)
    )


def replay():
    init()
    t0 = time.monotonic()
    patch = {}
    for j, i, k, n in proof.load(here / "update.xz"):
        assert (j, i, k) not in patch
        patch[j, i, k] = n
    work = []
    labels = []
    seen = set()
    for j, i, k, c, t in tasks():
        assert (j, i, k) not in seen
        seen.add((j, i, k))
        a = len(work)
        pro.visit(ta.data[j][0], c, patch.pop((j, i, k), t), work)
        labels.extend([(j, i)] * (len(work) - a))
    assert not patch and set(labels) == live()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        report = team.map(pro.price, work, chunksize=1)
    bounds = {}
    for k, (v, t, m) in zip(labels, report, strict=True):
        if k not in bounds or v < bounds[k]:
            bounds[k] = v

    def down(q):
        return (q.numerator * 10**10 - 1) // q.denominator

    out = [[j, i, down(proof.U + bounds[j, i])] for j, i in sorted(bounds)]
    print(
        "PASS signed cover",
        len(out),
        "rows,",
        len(seen),
        "old domains,",
        len(report),
        "final comparisons",
        sorted(Counter(m for v, t, m in report).items()),
    )
    print("Worst rows in ten-billionths", sorted(out, key=lambda a: a[-1])[:6])
    print("CPU %.2f wall %.2f" % (sum(t for v, t, m in report), time.monotonic() - t0))
    assert min(bounds.values()) > Q(-1, 100)
    return out


if __name__ == "__main__":
    if "--initial" in sys.argv:
        old()
    else:
        if "--pack" in sys.argv:
            pack()
        q = replay()
        dest = here / "energy.json"
        txt = json.dumps(q, separators=(",", ":")) + "\n"
        if "--pack" in sys.argv:
            dest.write_text(txt)
        else:
            assert txt == dest.read_text()
