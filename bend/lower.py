"""Signed cover with exact rescaling of selected fixed point witnesses."""

from pathlib import Path
import sys, json, time, lzma, os, math
from fractions import Fraction as Q
import multiprocessing as mp
from collections import Counter

wd = Path(__file__).resolve().parent
repo = wd.parent
sys.path.insert(0, str(repo))
from strict import lower as old
from strict import focus
from core.states import proof, ta
import branches

live = focus.live - {(3, 77), (8, 23), (8, 71), (8, 72), (7, 2), (3, 4)}


def incoming():
    mods = {(j, i, k): t for j, i, k, t in proof.load(repo / "strict/update.xz")}
    seen = set()
    for j, i, k, b, node in old.tasks():
        if (j, i) not in live:
            continue
        d = ta.data[j][0]

        def walk(v, n, p):
            if not v:
                assert n == ["E"]
                return
            if n[0] == "B":
                a, u = branches.children(d, v, n[1], n[2])
                yield from walk(a, n[3], p + "0")
                yield from walk(u, n[4], p + "1")
                return
            name = k + "-" + p
            assert (j, i, name) not in seen
            seen.add((j, i, name))
            yield j, i, name, v, n

        yield from walk(b, mods.get((j, i, k), node), "")


def rescale(j, v):
    assert len(v) == 1391 and type(v[991]) is int and 0 < v[991] <= 2**24
    u = v[991]
    w = [(1 if k >= 0 else -1) * math.isqrt((k * k << 44) // u) for k in v[:525]]
    w.extend((k << 34) // u for k in v[525:])
    w[945:991] = [0] * 46
    d = ta.data[j][0]
    for e in range(57):
        if d.opp.count(d.opp[e]) != 1:
            w[1163 + e] = 0
    return w


def promote(j, n):
    if n[0] == "Q":
        return ["Q", 10, 1.0e-7, n[-1]]
    assert n[0] in ["L", "H"]
    return ["Q", 8, 7e-7, rescale(j, n[-1])]


def value(j, b, n):
    w = []
    proof.descend(ta.data[j][0], b, n, w)
    assert len(w) == 1
    return proof.one(w[0])[0]


def measure(item):
    j, i, k, b, n = item
    q = value(j, b, n)
    t = q
    if q < Q(-84, 10000):
        a = promote(j, n)
        if max(map(abs, a[-1])) <= 2**42:
            t = value(j, b, a)
    return [j, i, k, n[0], float(q), float(t)]


def initial():
    t0 = time.monotonic()
    old.init()
    arr = list(incoming())
    print("incoming", len(arr), round(time.monotonic() - t0, 1), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        report = []
        for r in team.imap_unordered(measure, arr, chunksize=1):
            report.append(r)
            if len(report) % 500 == 0:
                print(
                    len(report),
                    round(time.monotonic() - t0, 1),
                    [
                        (t, sum(max(a, b) < t for *_, a, b in report))
                        for t in [-0.0096, -0.0094, -0.009, -0.0086]
                    ],
                    flush=True,
                )
    print("worst", sorted((max(a, b), j, i, k, h) for j, i, k, h, a, b in report)[:8])
    (wd / "build/values.json").write_text(json.dumps(report, separators=(",", ":")))


def pack(goal):
    # The numerical priorities are only used here to choose witnesses.
    vals = {
        (j, i, k): (v, n) for j, i, k, t, v, n in json.loads((wd / "build/values.json").read_text())
    }
    choices = {}
    for path in [wd / "build" / mode for mode in ["raise", "extra", "last", "again"]]:
        for f in path.glob("*.json"):
            j, i, k = f.stem.split(".")
            t = (int(j), int(i), k)
            v, x = json.loads(f.read_text())
            if x and (t not in choices or v > choices[t][0]):
                choices[t] = (v, x)
    data = []
    for key, (a, b) in sorted(vals.items()):
        if a >= goal:
            continue
        if b >= goal:
            n = ["R"]
        elif key in choices and choices[key][0] > max(a, b):
            n = choices[key][1]
        elif b > a:
            n = ["R"]
        else:
            continue
        data.append([*key, n])
    (wd / "energy.xz").write_bytes(
        lzma.compress(json.dumps(data, separators=(",", ":")).encode(), preset=2)
    )


def replay():
    start = time.monotonic()
    old.init()
    changes = {}
    for j, i, k, n in proof.load(wd / "energy.xz"):
        assert (j, i, k) not in changes
        changes[j, i, k] = n
    print(
        "Substitutions",
        len(changes),
        "rescaled or deepened",
        sum(n == ["R"] for n in changes.values()),
        flush=True,
    )
    jobs = []
    labels = []
    roots = 0
    for j, i, k, b, node in incoming():
        roots += 1
        n = changes.pop((j, i, k), node)
        if n == ["R"]:
            n = promote(j, node)
        a = len(jobs)
        proof.descend(ta.data[j][0], b, n, jobs)
        labels.extend([(j, i, k)] * (len(jobs) - a))
    assert not changes and set(k[:2] for k in labels) == live
    print("Coverage", roots, len(jobs), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 12))) as team:
        report = team.map(proof.one, jobs, chunksize=1)
    bounds = {}
    for (j, i, k), (v, t, m) in zip(labels, report, strict=True):
        if (j, i) not in bounds or v < bounds[j, i][0]:
            bounds[j, i] = (v, k)

    def down(q):
        return (q.numerator * 10**10 - 1) // q.denominator

    out = [[j, i, down(proof.U + v), k] for (j, i), (v, k) in sorted(bounds.items())]
    print(
        "PASS",
        len(live),
        "assignments,",
        len(jobs),
        "signed comparisons",
        sorted(Counter(m for v, t, m in report).items()),
    )
    print("Weakest", sorted(out, key=lambda a: a[2])[:6])
    print("CPU %.2f wall %.2f" % (sum(t for v, t, m in report), time.monotonic() - start))
    assert min(t[2] for t in out) >= 1676326224000
    return out


if __name__ == "__main__":
    if "--initial" in sys.argv:
        initial()
    else:
        if "--pack" in sys.argv:
            pack(float(sys.argv[-1]))
        text = json.dumps(replay(), separators=(",", ":")) + "\n"
        dst = wd / "energy.json"
        if "--pack" in sys.argv or "--save" in sys.argv:
            dst.write_text(text)
        else:
            assert text == dst.read_text()
