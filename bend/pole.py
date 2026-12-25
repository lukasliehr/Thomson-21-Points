from pathlib import Path
import sys

wd = Path(__file__).resolve().parent
repo = wd.parent
sys.path.insert(0, str(repo))
from whole import compare as cv
from core.states import slot, ta
from switches import graphs, ring


def cases():
    roots = cv.focus.st.original()
    for j, i in [(3, 10), (8, 2)]:
        T, G, R, marks = graphs(ta.rec[j, i])
        p = ta.rec[j, i]["to_record"]
        d = ta.data[j][0]
        inside = R & ring
        middle = {e for e in inside if all(set(e) & set(f) for f in inside)}
        assert len(inside) == 3 and len(middle) == 1
        for e in sorted(R - ta.C - middle):
            t = slot(p[e[0]], p[e[1]])
            _, q, sides = d.hinges[d.edges.index(t)]
            c = [z.copy() for z in roots[j, i]]
            assert c[t][0] >= 440000 and c[q][1] <= 440000
            c[t][1] = min(c[t][1], 449800)
            c[q][0] = max(c[q][0], 426800)
            for s in sides:
                c[s][0] = max(c[s][0], 551500)
            if all(l < h for l, h in c) and d.refine(c):
                yield (j, t, 0, i + 1), c, e


import json, lzma, os, time
import multiprocessing as mp
from collections import Counter
from whole import verify


def pack():
    packet = []
    for key, b, e in cases():
        folder = wd / "build/extras" / (".".join(map(str, key)))
        n = verify.collect(folder)
        if n is not None:
            packet.append([key, cv.digest(b), n])
    (wd / "pole.xz").write_bytes(
        lzma.compress(json.dumps(packet, separators=(",", ":")).encode(), preset=2)
    )


def replay():
    cv.init()
    start = time.monotonic()
    v = json.loads(lzma.decompress((wd / "pole.xz").read_bytes()))
    table = {tuple(key): (h, n) for key, h, n in v}
    assert len(table) == len(v)
    work = []
    kept = []
    for key, b, e in cases():
        j, t, _, raw = key
        if key not in table:
            continue
        h, n = table.pop(key)
        assert h == cv.digest(b)
        for q, node in verify.visit(ta.data[j][0], b, n):
            work.append((key, q, node, False))
        kept.append([j, raw - 1, *e])
    assert not table and [3, 10, 1, 5] in kept and [8, 2, 1, 5] in kept
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        rep = team.map(verify.check, work, chunksize=1)
    print("PASS additional genuine contacts on the 58-contact graph", kept)
    print(
        "PASS",
        len(work),
        "comparisons",
        sorted(Counter(n[0] for k, q, n, r in work).items()),
        "minimum excess in trillionths",
        min(rep),
        "time",
        round(time.monotonic() - start, 2),
    )
    return kept


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack()
    z = json.dumps(replay(), separators=(",", ":")) + "\n"
    dest = wd / "pole.json"
    if "--pack" in sys.argv:
        dest.write_text(z)
    else:
        assert z == dest.read_text()
