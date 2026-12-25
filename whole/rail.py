"""Verify two adjacent genuine edges on the ring and export the hull labels."""

from collections import Counter
from itertools import combinations
import json
import lzma
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import adjacent, codes, compare as cv, ring, verify
from core.states import ta
import bands
import switches

here = cv.here
archive = here / "rail.xz"


def roots():
    for key, b, count in adjacent.singles():
        j, t, orb, v = key[:4]
        n = len(ring.choices(j, v - 1))
        assert n in (2, 3) and orb == 9
        yield "extra", key, b, count, "single" if n == 2 else "middle"
    for key, b, count in ring.cases():
        yield "joint2", key, b, count, "all but one"
    for key, b, count in adjacent.cases():
        yield "opposite", key, b, count, "opposite"


def pack():
    items = []
    for name, key, b, count, kind in roots():
        folder = here / "build" / name / ".".join(map(str, key))
        node = verify.collect(folder)
        assert node is not None, key
        items.append([name, key, cv.digest(b), node])
    print("Pack", len(items), "trees", flush=True)
    data = json.dumps(items, separators=(",", ":")).encode()
    archive.write_bytes(lzma.compress(data, preset=2))


def replay():
    raw = json.loads(lzma.decompress(archive.read_bytes()))
    data = {(name, tuple(key)): (h, n) for name, key, h, n in raw}
    assert len(raw) == len(data)
    seen = set()
    counts = Counter()
    leaves = Counter()
    jobs = []
    for name, key, b, count, kind in roots():
        assert (name, key) not in seen
        seen.add((name, key))
        h, node = data[name, key]
        assert cv.digest(b) == h
        counts[kind] += count
        d = ta.data[key[0]][0]
        for c, leaf in verify.visit(d, b, node):
            jobs.append((key, c, leaf, name != "extra"))
            leaves[kind, leaf[0]] += 1
    assert set(data) == seen
    assert counts == Counter({"single": 80, "middle": 10, "all but one": 38, "opposite": 4})
    print("Verify", archive.name, len(raw), "trees", dict(counts), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        scores = list(team.imap_unordered(verify.check, jobs, chunksize=1))
    print(
        "PASS", archive.name, len(scores), "strict comparisons,",
        "minimum excess in trillionths", min(scores), flush=True,
    )
    print("Terminal counts", dict(leaves))


def labels():
    # The possible change in the main C proof uses an automorphism
    # of the joint domain. Reapply the universal bounds there.
    p = bands.exchange
    r = ta.rec[3, 0]
    T, G, R, _ = switches.graphs(r)
    assert sorted(p) == list(range(21))
    assert all(switches.image(p, B) == B for B in (T, G, R))
    assert switches.transport(r, p) == r["intervals"]
    switches.check_faces(T, p)
    assert tuple(ta.alts[0][:2]) == (3, 0)
    assert switches.image(p, ta.C) == switches.image(ta.alts[0][2], ta.C)
    assert switches.move(p, (16, 20)) == (10, 12)

    for g in ta.groups:
        assert sorted(g) == list(range(21))
        assert switches.image(g, ta.C) == ta.C
        assert switches.image(g, switches.ring) == switches.ring
    # In a placement g, vertex a in the final labels is old vertex g[a].
    positions = {}
    for e, f in combinations(sorted(switches.ring), 2):
        if set(e) & set(f):
            positions[e, f] = next(
                k for k, g in enumerate(ta.groups) if switches.image(g, ring.ends) == {e, f}
            )
    assert len(positions) == 4
    return p, positions


def export(save):
    p, positions = labels()
    rows = []
    for j, i in sorted(cv.focus.live):
        edges = sorted(ring.choices(j, i))
        if (j, i) in cv.doubles:
            assert edges == ring.ends
        n = len(edges)
        assert 2 <= n <= 4
        options = []
        for m in range(2, n + 1):
            for subset in combinations(edges, m):
                # If n=3 the middle is mandatory. If n=4 an opposite
                # pair cannot both be missing. These are simultaneous.
                omitted = set(edges) - set(subset)
                if n == 3 and any(all(set(e) & set(x) for x in edges) for e in omitted):
                    continue
                if any(not (set(e) & set(f)) for e, f in combinations(omitted, 2)):
                    continue
                idx = min(positions[pair] for pair in combinations(subset, 2) if pair in positions)
                assert switches.image(ta.groups[idx], ring.ends) <= set(subset)
                options.append([subset, idx])
        assert options
        rows.append(dict(case=j, index=i, ring=edges, possibilities=options))
    print("PASS two adjacent genuine ring contacts on all 56 assignments")
    result = dict(exchange_3_0=p, permutations=ta.groups, assignments=rows, graphs=codes.compute())
    print("PASS 54 common genuine hull contacts, at most three triangulated hull types")
    s = json.dumps(result, separators=(",", ":")) + "\n"
    dest = here / "ring.json"
    if save:
        dest.write_text(s)
    else:
        assert s == dest.read_text()


if __name__ == "__main__":
    start = time.monotonic()
    cv.init()
    if "--pack" in sys.argv:
        pack()
    replay()
    export("--pack" in sys.argv)
    print("Seconds", round(time.monotonic() - start, 2))
