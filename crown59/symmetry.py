"""Simultaneous 3/77 label tests and the six unordered intersections."""

from pathlib import Path
import json
import lzma
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st
from core import tasks
from kernel import slot, pairs
from contacts import digest, exact
from switches import graphs, image, move

exchange = (0, 4, 15, 8, 1, 18, 13, 19, 3, 10, 9, 20, 14, 6, 12, 2, 17, 16, 5, 7, 11)
polar = {(0, 2), (0, 15)}


def verify_label():
    # The applicable bounds in core/states.py are necessary for the
    # individual exact assignment. Check that the exchange preserves its input.
    r = tasks.rec[3, 77]
    d, initial, _ = tasks.data[3]
    p = r["to_record"]
    assert sorted(exchange) == list(range(21))
    assert all(exchange[exchange[i]] == i for i in range(21))
    T, G, R, marks = graphs(r)
    assert all(image(exchange, B) == B for B in (T, G, R, polar))
    assert move(exchange, (0, 2)) == (0, 15)
    assert {(move(exchange, e), move(exchange, f)) for e, f in marks.items()} == set(marks.items())
    P = [p[exchange[p.index(i)]] for i in range(21)]
    q = [slot(P[a], P[b]) for a, b in pairs]
    assert q in d.perms
    assert all(initial[q[k]] == initial[k] for k in range(210))
    S = json.loads((tree / "continuum/open_patterns.json").read_text())["3"]["changes"][77]
    assert sorted(q[t] for t in S) == sorted(S)
    base = exact(d, initial, S)
    assert base and all(base[q[k]] == base[k] for k in range(210))
    assert {t for t, (lo, hi) in enumerate(base) if lo >= 440000} == {
        slot(p[i], p[k]) for i, k in G
    }
    assert len(d.perms) == 2
    print("PASS 3/77 exchange preserves T, G, R, both crossing pairs and the exact assignment input")
    return d, p, q


def verify_paths(d, q, rows):
    # The first cover may use permutations to implement splits. In 3/77
    # none of the splits leading to a retained leaf moves the split slot.
    original = st.original()[3, 77]
    doc = json.loads(lzma.decompress((here / "cover.xz").read_bytes()))
    (_, _, row, h, top, _), = (e for e in doc if e[:2] == [3, 77])
    assert digest(original) == h and row.encode()+b"\n" == d.row
    used = set()
    for path, _ in rows:
        node, b = top, original
        for bit in path:
            tag, t, v, left, right = node
            assert tag == "B" and bit in "01"
            assert q[t] == t or any(b[k] != b[q[k]] for k in range(210))
            side = int(bit)
            b = d.child(b, t, 1-side, v)
            assert b
            node = (left, right)[side]
        assert node == ["O"] and path not in used
        used.add(path)
    print("PASS all", len(rows), "retained paths preserve the given labels")


def combine():
    d, p, q = verify_label()
    doc = json.loads((here / "residual.json").read_text())
    rows, = (v for j, i, v in doc if (j, i) == (3, 77))
    assert len(rows) == 11
    verify_paths(d, q, rows)
    S = [slot(p[i], p[k]) for i, k in pairs]
    U = [slot(*move(exchange, e)) for e in pairs]
    assert all(S[U[k]] == q[S[k]] for k in range(210))
    valid = set()
    out = []
    for a, (first, A) in enumerate(rows):
        for b, (second, B) in enumerate(rows):
            c = [[max(lo, B[t][0]), min(hi, B[t][1])] for (lo, hi), t in zip(A, U, strict=True)]
            if any(lo >= hi for lo, hi in c):
                continue
            valid.add((a, b))
            if a > b:
                continue
            boxes = [None] * 210
            for t, r in zip(S, c, strict=True):
                boxes[t] = r.copy()
            assert d.refine(boxes)
            out.append(dict(ids=[a, b], paths=[first, second], intervals=c, record_intervals=boxes))
    assert len(valid) == 11 and valid == {(b, a) for a, b in valid}
    assert [r["ids"] for r in out] == [[0, 3], [1, 2], [4, 4], [5, 9], [6, 8], [7, 10]]
    print("PASS 11 nonempty ordered intersections out of 121, six up to the exchange")
    for v in out:
        print("PASS", v["ids"], *v["paths"])
    for k, e in enumerate(pairs):
        orig = min(B[k][0] for _, B in rows)
        final = min(v["intervals"][k][0] for v in out)
        if final > orig:
            print("Common lower bound", e, orig, "to", final)
    return dict(case=3, index=77, to_record=p, exchange=exchange,
                polar_sum=[sorted(polar), 950000, 1120000], rows=out)


if __name__ == "__main__":
    text = json.dumps(combine(), separators=(",", ":")) + "\n"
    dest = here / "intersections.json"
    if "--save" in sys.argv:
        dest.write_text(text)
    else:
        assert dest.read_text() == text
