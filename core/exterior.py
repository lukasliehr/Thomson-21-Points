"""Two extremal spokes, 16 simultaneous bounds, and a 39-input chart using only C."""

from pathlib import Path
import sys, json, argparse, itertools
from collections import Counter

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import tasks as ta
from core.states import latest
from kernel import pairs, slot
from gate.bounds import strongest
from export import orient, sides
from itertools import combinations

C = ta.C
P = ta.groups
R = [(8, 14), (3, 12)]
L = strongest()
M = {e: u for f, u in zip(R, [619000, 648000], strict=True) for e in ta.orbit(f)}
w = {e: u - L[e] for e, u in M.items()}
assert len(M) == 16 and set(M) < set(L) and min(w.values()) > 0


def move(e, p):
    return tuple(sorted(p[x] for x in e))


def pull(b, p):
    return [b[slot(*move(e, p))] for e in pairs]


def common(table):
    # A fixed reference completion works after every permitted reindexing.
    F = sorted(tuple(sorted(f)) for f in table["common_faces"])
    original = set(map(tuple, table["edges"]))
    o = orient(original, F[0])

    def edge(a, b):
        return tuple(sorted((a, b)))

    def plan(f):
        fs = [f]
        seen = set(f)
        dep = dict.fromkeys(f, 0)
        for t in fs:
            for g in F:
                if len(set(t) & set(g)) == 2 and len(set(g) - seen) == 1:
                    (k,) = set(g) - seen
                    dep[k] = 1 + max(dep[z] for z in set(g) & seen)
                    fs.append(g)
                    seen.add(k)
        return len(set(range(21)) - seen), max(dep.values()), fs

    n, h, seq = min(plan(f) for f in F)
    assert n == 1 and len(seq) == 18 and set(range(21)) - set(itertools.chain(*seq)) == {17}
    root = list(o[seq[0]])
    used = set(root)
    coords = [edge(a, b) for a, b in combinations(root, 2)]
    steps = []
    for f in seq[1:] + [(6, 7, 17)]:
        (k,) = set(f) - used
        ((a, b),) = [z for z in sides(o[f]) if k not in z]
        if k != 17:
            assert edge(a, b) in coords
        else:
            assert edge(a, b) == (6, 7)
        coords.extend([edge(a, k), edge(b, k)])
        used.add(k)
        steps.append([len(steps) + 1, a, b, k])
    assert len(set(coords)) == len(coords) == 39 and set(coords) <= C
    assert used == set(range(21))
    for p in P:
        other = {move(e, p) for e in original}
        g = orient(other, F[0])
        assert all(g[t] == o[t] for t in F)
    out = dict(root=root, coordinates=coords, steps=steps)
    from flint import arb as A, ctx

    ctx.prec = 448
    sys.path.insert(1, str(tree / "advance/final"))
    import reconstruct as rec

    rec.chart = out
    for name in ["local/reference.txt", "bridge/saddle.txt", "push/stationary/second.txt"]:
        X = [
            rec.norm(list(map(A, map(int, s.split()))))
            for s in (tree / name).read_text().splitlines()
        ]
        Y = rec.reconstruct([rec.dot(X[i], X[j]) for i, j in coords])
        assert all(abs(rec.dot(Y[i], Y[j]) - rec.dot(X[i], X[j])) < A("1e-95") for i, j in pairs)
    print("PASS 39 common contact inputs in all branch labels, three tables to 1e-95")
    return out


def restrict(box, e, band="all"):
    assert e in R and band in ["all", "near", "far"]
    u = slot(*e)
    b = [r.copy() for r in box]
    b[u][1] = min(b[u][1], M[e])
    if band == "near":
        b[u][0] = max(b[u][0], L[e])
    if band == "far":
        b[u][1] = min(b[u][1], L[e])
    for f, h in M.items():
        v = slot(*f)
        b[v][0] = max(b[v][0], h + (b[u][0] - M[e]) * w[f] // w[e])
        b[u][1] = min(b[u][1], M[e] - (h - b[v][1]) * w[e] // w[f])
    if any(a >= c for a, c in b):
        return None
    return b


def branch(box, e, band):
    b = restrict(box, e, band)
    if not b:
        return None
    return dict(
        edge=e,
        threshold=M[e],
        band=band,
        intervals=b,
        inequalities=[
            [a, c, w[e], w[a, c], w[e] * M[a, c] - w[a, c] * M[e]]
            for a, c in sorted(M)
            if (a, c) != e
        ],
        near_any_below=[[a, c, L[a, c]] for a, c in sorted(set(L) - set(M))],
    )


def expanded():
    boxes = latest()
    for (j, i), b in sorted(boxes.items()):
        r = ta.rec[j, i]
        T = set(map(tuple, ta.chart["edges"])) | {
            tuple(q[int(t)]) for t, q in zip(r["word"], ta.chart["choices"], strict=True)
        }
        for k, g in enumerate(P):
            c = pull(b, g)
            Q = [r["to_record"][x] for x in g]
            G = tuple(e for e, (a, h) in zip(pairs, c, strict=True) if a >= 440000)
            selected = tuple(e for e in pairs if move(e, g) in T)
            assert C <= set(G) and C <= set(selected)
            yield (j, i, k), Q, G, selected, c


def envelope(items):
    return [[min(a for a, h in z), max(h for a, h in z)] for z in zip(*items, strict=True)]


def certify():
    cc = json.loads((here / "corners.json").read_text())
    plan = common(cc)
    assert len(P) == 8
    for p in P:
        assert sorted(p) == list(range(21)) and {move(e, p) for e in C} == C
        for D in (M, L):
            assert {move(e, p): m for e, m in D.items()} == D
    assert all(len(set(move(e, p) for p in P)) == 8 for e in R)
    rows = list(expanded())
    assert len(rows) == 63 * 8 and len(set(k for k, *_ in rows)) == len(rows)
    base = envelope(r[-1] for r in rows)
    assert all(pull(base, p) == base for p in P)
    assert all(l <= a < b <= h for (l, h), (a, b) in zip(ta.ev["envelope"], base, strict=True))
    fixed = [e for e, (a, b) in zip(pairs, base, strict=True) if a >= 440000]
    extra = [e for e, (a, b) in zip(pairs, base, strict=True) if a < 440000 < b]
    assert set(fixed) == C and len(extra) == 10
    print(
        "Transported rows",
        len(rows),
        "distinct T,G lists",
        len(set((t, g) for _, _, g, t, _ in rows)),
    )
    bits = sorted(set("".join(str(int(e in g)) for e in extra) for _, _, g, _, _ in rows))
    print("Distinct contact strings", len(bits), "on", extra)
    outer = []
    for e in R:
        event = branch(base, e, "all")
        for key, p, g, t, b in rows:
            a = restrict(b, e)
            if a is not None:
                assert all(
                    l <= x < y <= h for (l, h), (x, y) in zip(event["intervals"], a, strict=True)
                )
        print(
            "PASS exterior",
            e,
            "pivot",
            event["intervals"][slot(*e)],
            "orbit floors",
            [min(event["intervals"][slot(*z)][0] for z in ta.orbit(f)) for f in R],
        )
        outer.append(event)
    return dict(
        scale=1000000,
        contacts=fixed,
        variable=extra,
        strings=bits,
        reconstruction=plan,
        envelope=base,
        permutations=P,
        events=outer,
    )


def show(idx, band, case, permutation):
    tab = json.loads((here / "exterior.json").read_text())
    e = R[idx]
    if case is None:
        return branch(tab["envelope"], e, band)
    key = (*case, permutation)
    for k, p, g, t, b in expanded():
        if k != key:
            continue
        row = branch(b, e, band)
        if row:
            row.update(row=k, to_record=p, contacts=g, original_triangulation=t)
        return row
    raise ValueError("unknown 63-row assignment")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("event", type=int, nargs="?", choices=[0, 1])
    parser.add_argument("--band", choices=["all", "near", "far"], default="all")
    parser.add_argument("--case", nargs=2, type=int)
    parser.add_argument("--permutation", type=int, choices=range(8), default=0)
    parser.add_argument("--save", action="store_true")
    a = parser.parse_args()
    if a.event is not None:
        print(json.dumps(show(a.event, a.band, a.case, a.permutation), separators=(",", ":")))
    else:
        text = json.dumps(certify(), separators=(",", ":")) + "\n"
        dst = here / "exterior.json"
        if a.save:
            dst.write_text(text)
        else:
            assert dst.read_text() == text
