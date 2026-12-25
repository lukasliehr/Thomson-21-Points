"""Verify the optional partial trees and emit the uncovered 58-contact domains."""

import sys, json, lzma
from collections import Counter

if __package__:
    from . import law, traverse
else:
    import law, traverse
from strict import focus
from core.states import slot, pairs, ta
from switches import graphs
import branches


def walk(j, i, b, path, work, opened):
    # A missing leaf must never count as a proof of exclusion.
    row = f"{j}.{i}"
    for f in [
        law.here / "build/lenses" / row / ("r" + path),
        law.tree / "flux/build/return" / row / ("r" + path),
    ]:
        if f.is_file():
            break
    else:
        if b is not None:
            opened[path] = b
        return
    n = json.loads(f.read_text())
    d = ta.data[j][0]
    if n[0] == "B" and len(n) == 3:
        assert b
        a, c = branches.children(d, b, n[1], n[2])
        walk(j, i, a, path + "0", work, opened)
        walk(j, i, c, path + "1", work, opened)
    else:
        law.visit(d, b, n, work)


def remaining():
    law.begin()
    roots = focus.st.original()
    work = []
    labels = []
    res = []
    for j, i in [(3, 10), (8, 2)]:
        begin = len(work)
        opened = {}
        walk(j, i, roots[j, i], "", work, opened)
        labels.extend([(j, i)] * (len(work) - begin))
        assert opened and len(work) > begin
        print(
            "Unresolved before new caps",
            j,
            i,
            len(opened),
            sorted(Counter(map(len, opened)).items()),
            flush=True,
        )
        r = ta.rec[j, i]
        P = r["to_record"]
        T, G, R, M = graphs(r)
        assert len(G) == 58 and len(M) == 2
        (e,) = T & set(M)
        p, q = [slot(P[x], P[y]) for x, y in (e, M[e])]
        d = ta.data[j][0]
        rows = []
        for path, b in sorted(opened.items()):
            # The sum cut is used only after all symmetry operations on the path.
            b[p][1] = min(b[p][1], 940000 - b[q][0])
            b[q][1] = min(b[q][1], 470000, 940000 - b[p][0])
            if not all(l < h for l, h in b) or not d.refine(b):
                continue
            rows.append([path, [b[slot(P[x], P[y])] for x, y in pairs]])
        res.append([j, i, rows])
    traverse.process(work, labels)
    for j, i, rows in res:
        print("Retained after sum cut", j, i, len(rows))
    return res


if __name__ == "__main__":
    text = json.dumps(remaining(), separators=(",", ":")).encode()
    file = law.here / "open58.xz"
    if "--save" in sys.argv:
        file.write_bytes(lzma.compress(text, preset=2))
    else:
        assert lzma.decompress(file.read_bytes()) == text
    print("PASS partial coverage only, both assignments remain open.")
