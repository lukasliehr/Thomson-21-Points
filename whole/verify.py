"""Directed replay and export. The optional --pack mode collects discovery trees."""

from collections import Counter
from fractions import Fraction as Q
import json
import lzma
import multiprocessing as mp
import os
import sys
import time

if __package__:
    from . import compare as cv, swapped, report
else:
    import compare as cv
    import swapped
    import report

here = cv.here


def constants():
    # m bounds each of M+z and M-z.
    D, m = Q(".15147"), Q(".7555")
    assert 4 * (Q(".72") - D * m) / (1 - D) > Q("2.854")
    assert Q("2.854") - 2 * m - Q(".7915") == Q(".5515")
    assert Q("2.854") - 2 * Q(".44") == Q("1.974")
    # Optional ordering and gap bounds in README.
    a, b = Q(".2751"), Q(".28")
    h, ell = Q("1.005"), Q(".078")
    assert Q(".72") + b * D**2 < Q(".72") * h**2
    assert Q(".7915") - Q("2.854") / 4 == ell
    assert b / h - ell > b * D
    assert a / h * (1 - 2 * D**2 * b / Q(".72")) > ell
    assert (1 - D)**2 * (b / h**2 - ell**2 / a) > 2 * Q(".303")**2
    print("PASS four-side, individual and ordering bounds")


def roots(pair):
    return (swapped if pair else cv).cases()


def collect(folder, path=""):
    f = folder / ("r" + path)
    if not f.exists():
        return None
    n = json.loads(f.read_text())
    if n[0] == "B":
        for end in "01":
            h = collect(folder, path + end)
            if h is None:
                return None
            n.append(h)
    return n


def files(pair):
    name = "swapped" if pair else "base"
    return here / "build" / name, here / (name + ".xz")


def pack(pair):
    root, archive = files(pair)
    items = []
    for key, b, _ in roots(pair):
        node = collect(root / ".".join(map(str, key)))
        if pair or key != swapped.exception:
            assert node is not None, key
        if node is not None:
            items.append([key, cv.digest(b), node])
    print("Pack", archive.name, len(items), "complete trees", flush=True)
    data = json.dumps(items, separators=(",", ":")).encode()
    archive.write_bytes(lzma.compress(data, preset=2))


def visit(d, b, node):
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        _, t, q, left, right = node
        assert type(t) is type(q) is int and 0 <= t < 210 and b[t][0] < q < b[t][1]
        yield from visit(d, d.child(b, t, 1, q), left)
        yield from visit(d, d.child(b, t, 0, q), right)
        return
    assert node[0] in ("L", "H", "Q")
    yield b, node


def check(task):
    key, b, node, pair = task
    j, t, u = key[:3]
    s = cv.check(cv.ta.data[j][0], b, t, node, u if pair else None)
    assert s > 0, (key, node[0], s)
    return Q(s) * 10**12 // 1


def replay(pair):
    t0 = time.monotonic()
    _, archive = files(pair)
    arr = json.loads(lzma.decompress(archive.read_bytes()))
    data = {tuple(key): (h, n) for key, h, n in arr}
    assert len(data) == len(arr)
    seen = set()
    counts = Counter()

    def tasks():
        for key, b, num in roots(pair):
            if key not in data:
                assert not pair and key == swapped.exception
                continue
            h, n = data[key]
            assert cv.digest(b) == h and key not in seen
            seen.add(key)
            counts["placements"] += num
            d = cv.ta.data[key[0]][0]
            for box, leaf in visit(d, b, n):
                counts[leaf[0]] += 1
                yield key, box, leaf, pair

    # Traverse on the main process while the workers verify the leaves.
    print("Verify", archive.name, len(data), "trees", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        scores = list(team.imap_unordered(check, tasks(), chunksize=1))
    assert seen == set(data)
    print(
        "PASS", archive.name, dict(counts), len(scores), "strict comparisons,",
        "minimum excess in trillionths", min(scores),
        "seconds", round(time.monotonic() - t0, 2), flush=True,
    )
    return seen


if __name__ == "__main__":
    constants()
    cv.init()
    for pair in [True, False]:
        if pair and "--base" in sys.argv:
            continue
        if not pair and "--swapped" in sys.argv:
            continue
        if "--pack" in sys.argv:
            pack(pair)
        done = replay(pair)
    if "--base" not in sys.argv and "--swapped" not in sys.argv:
        report.summary(done)
