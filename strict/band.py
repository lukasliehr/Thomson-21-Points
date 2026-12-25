"""Verify complete exclusions of small D1 spokes in the enlarged band."""

if __package__:
    from . import check as pro, maps, focus
else:
    import check as pro, maps, focus
import json, lzma, sys, os, time
from collections import Counter
import multiprocessing as mp
from contacts import digest
from core.states import ta

here = pro.here


def double(k):
    return ta.rec[k[:2]]["map_id"] in (92, 145)


def collect(key, path=""):
    f = here / "build/band" / (".".join(map(str, key))) / ("r" + path)
    node = json.loads(f.read_text())
    if node[0] == "B":
        node.extend([collect(key, path + s) for s in "01"])
    return node


def pack(small=False):
    a = []
    for k, b in focus.gated():
        if small and not double(k):
            continue
        try:
            n = collect(k)
        except FileNotFoundError:
            assert not double(k)
            continue
        a.append([list(k), digest(b), n])
    (here / "band.xz").write_bytes(
        lzma.compress(json.dumps(a, separators=(",", ":")).encode(), preset=2)
    )


def replay():
    pro.proof.begin()
    pro.high.init()
    start = time.monotonic()
    keys = dict(focus.gated())
    assert len(keys) == 338 and sum(map(double, keys)) == 130
    blocks = pro.proof.load(here / "band.xz")
    work = []
    covered = []
    cost = Counter()
    for key, h, node in blocks:
        k = tuple(key)
        b = keys.pop(k)
        assert h == digest(b)
        prev = len(work)
        maps.plain(ta.data[k[0]][0], b, node, work)
        covered.append(k)
        cost[double(k)] += len(work) - prev
    assert not any(double(k) for k in keys)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        rep = team.map(pro.price, work, chunksize=1)
    assert all(v > 0 for v, t, k in rep)
    openrows = sorted({k[:2] for k in keys})
    print("PASS simultaneous B>=.609, A>=.641 plus D1 failure")
    print("PASS double crossings:", sum(map(double, covered)), "boxes,", cost[True], "comparisons")
    print("PASS others:", sum(not double(k) for k in covered), "boxes,", cost[False], "comparisons")
    print("Open", len(keys), "events on", len(openrows), "assignments")
    print("Positive excess in trillionths", min(v for v, t, k in rep) * 10**12 // 1)
    print("CPU %.2f wall %.2f" % (sum(t for v, t, k in rep), time.monotonic() - start))
    return dict(possible=sorted(keys), excluded=sorted(covered), assignments=openrows)


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack("--double" in sys.argv)
    result = replay()
    dest = here / "spokes.json"
    s = json.dumps(result, separators=(",", ":")) + "\n"
    if "--pack" in sys.argv:
        dest.write_text(s)
    else:
        assert dest.read_text() == s
