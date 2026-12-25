"""Apply the geometric and local screens to one exact remaining contact pattern."""

from functools import lru_cache
import argparse
import json
from contacts import subproblem
from domain import here, tree, slot, M
from screen import chart, reconstruct, setup, terminal, matching


@lru_cache(None)
def scores():
    cuts = json.loads((tree / "push/projector/cuts.json").read_text())
    (weights,) = [row["linear"] for row in cuts if row["tag"] == "Z"]
    assert len(weights) == 210
    yield_rows = [("projector-Z", list(enumerate(weights)), (36290 - 18 * M) * (1 << 42))]
    ref = chart()["permutations"]["8"]
    for i, c in enumerate(json.loads((tree / "extend21/edges.json").read_text())):
        terms = [
            (slot(ref.index(u), ref.index(v)), w)
            for (u, v), w in zip(c["edges"], c["w"], strict=True)
        ]
        yield_rows.append((f"edge-test-{i}", terms, c["limit"] * M))
    return yield_rows


def affine(b):
    for name, row, limit in scores():
        if sum(w * b[t][int(w > 0)] for t, w in row) <= limit:
            return name


def assess(j, index, box=None):
    """Use half-open subproblem endpoints and optional additional closed input bounds."""
    c = chart()
    item = subproblem(j, index)
    b = item["intervals"]
    if box is not None:
        assert len(box) == 39
        for e, (l, h) in zip(c["coordinates"], box, strict=True):
            assert type(l) == int and type(h) == int and l <= h
            row = b[slot(*e)]
            row[0] = max(l, row[0])
            row[1] = min(h + 1, row[1])
        if any(l >= h for l, h in b):
            return "interval"
    if not reconstruct(c, b):
        return "reconstruction"
    d, order = setup(j)
    record = [None] * 210
    for t, bound in zip(order, b, strict=True):
        record[t] = bound
    if not d.refine(record) or not matching(d, record):
        return "geometry"
    return terminal(c, b) or affine(b) or "open"


def check():
    from screen import centers, Q
    from collections import Counter

    counts = Counter()
    for j, row in json.loads((here / "open_patterns.json").read_text()).items():
        for i, S in enumerate(row["changes"]):
            counts[assess(int(j), i)] += 1
    print("Exact pattern root results", dict(counts))
    P = centers()[0]
    assert affine([[l * M // Q, h * M // Q + 1] for l, h in P]) == "projector-Z"

    def tiny(g):
        return [
            [g[slot(*e)][0] * M // Q, g[slot(*e)][1] * M // Q + 1] for e in chart()["coordinates"]
        ]

    assert assess(8, 0, tiny(P)) == "candidate-39"
    assert all(assess(j, i, tiny(P)) == "interval" for j, i in [(3, 212), (3, 213)])
    print(
        "PASS 39-product candidate control, two incompatible assignments and the affine Z control"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", nargs=2, type=int, metavar=("FAMILY", "INDEX"))
    parser.add_argument("--box", help="Closed integer intervals in reference order, in millionths")
    args = parser.parse_args()
    if args.case:
        print(assess(*args.case, json.loads(open(args.box).read()) if args.box else None))
    else:
        check()
