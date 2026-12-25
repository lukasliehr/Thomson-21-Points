"""Choose labels to make the undecided contact list small across all three cases."""

from pathlib import Path
import sys, json, itertools

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree / "continuum"))
from contacts import inputs, pairs, images, slot


def problem():
    rec = json.loads((tree / "continuum/remaining.json").read_text())
    core = set(map(tuple, rec["coordinates"] + rec["remaining_common"])) - {(1, 5), (6, 7), (6, 20)}
    assert len(core) == 52
    alt = {i for i in core if {12, 13, 14, 15}.intersection(i)}
    assert len(alt) == 24
    active = json.loads((tree / "continuum/open_patterns.json").read_text())
    return rec, core, alt, active


def make(j, i, d, b, rec, active):
    s = tuple(active[str(j)]["changes"][i])
    p = rec["permutations"][str(j)]
    assert sorted(p) == list(range(21))
    for k in images(d, b, s):
        G = set(d.edges) ^ set(k)
        lab = set()
        for u, w in pairs:
            if slot(p[u], p[w]) in G:
                lab.add((u, w))
        yield lab, k


def mask(G):
    return sum(1 << slot(*e) for e in G)


def edges(m):
    return [p for i, p in enumerate(pairs) if m >> i & 1]


def choose(sources):
    keep = {0}
    for _, masks in sorted(
        sources.items(), key=lambda z: (len(z[1]), -min(q.bit_count() for q in z[1]))
    ):
        update = {p | q for p in keep for q in masks}
        keep = set()
        for p in sorted(update, key=int.bit_count):
            if all(p & q != q for q in keep):
                keep.add(p)
    return keep


def analyze(surviving):
    rec, C, A, active = problem()
    data = inputs()
    cases = {}
    allG = []
    for j in (3, 7, 8):
        d, b, _ = data[j]
        for i in surviving[str(j)]:
            group = {}
            for G, k in make(j, i, d, b, rec, active):
                allG.append(G)
                assert C - G <= A
                group[mask(C ^ G)] = k
            cases[j, i] = group
    print(
        "All images",
        len(allG),
        "forced",
        len(set.intersection(*allG)),
        "union",
        len(set.union(*allG)),
    )
    keep = choose(cases)
    u = mask(C)
    sel = min(keep, key=lambda q: (q.bit_count(), (q & u).bit_count(), q))
    pick = {key: min(k for q, k in group.items() if q & sel == q) for key, group in cases.items()}
    blocks = []
    for j in (3, 7, 8):
        d, b, _ = data[j]
        indices = surviving[str(j)]
        slots = [pick[j, i] for i in indices]
        assert all(
            tuple(x) in images(d, b, tuple(active[str(j)]["changes"][i]))
            for x, i in zip(slots, indices, strict=True)
        )
        blocks.extend([j, i, s] for i, s in zip(indices, slots, strict=True))
    print(
        "Selected labels, contacts forced",
        len(edges(u & ~sel)),
        "union",
        len(edges(u | sel)),
        "variable pairs",
        sel.bit_count(),
        "missing from core",
        edges(u & sel),
        "possible outside",
        edges(sel & ~u),
    )
    return {"forced": edges(u & ~sel), "variable": edges(sel), "representatives": blocks}


if __name__ == "__main__":
    from search import assemble

    entries = assemble.items(here / sys.argv[1])
    live = {str(j): [i for h, i, *_ in entries if h == j] for j in [3, 7, 8]}
    analyze(live)


def reconstruct(chart):
    """Produce a single face sequence using only actual contacts as inputs."""
    rec, C, A, active = problem()
    K = set(map(tuple, chart["forced"]))
    assert len(K) >= 49 and K <= C
    faces = rec["oriented_faces"]

    def pair(i, k):
        return tuple(sorted((i, k)))

    def side(f):
        return [(f[i], f[(i + 1) % 3]) for i in range(3)]

    def plan(root):
        Y = set(root)
        coords = [pair(*e) for e in itertools.combinations(root, 2)]
        steps = []
        levels = {v: 0 for v in root}
        queue = [root]
        for f in queue:
            t = f if len(f) == 3 else f[1:]
            for u in faces:
                if len(set(t) & set(u)) != 2 or len(set(u) & Y) != 2:
                    continue
                (k,) = set(u) - Y
                ((i, j),) = [e for e in side(u) if k not in e]
                more = [pair(i, k), pair(j, k)]
                if not set(more) <= K:
                    continue
                assert pair(i, j) in coords
                levels[k] = 1 + max(levels[i], levels[j])
                Y.add(k)
                queue.append(u)
                coords.extend(more)
                steps.append([levels[k], i, j, k])
        if Y == set(range(21)) - {17}:
            for a, b in [(7, 6), (6, 20)]:
                if not any((a, b) in side(f) and 17 in f for f in faces):
                    continue
                if not {pair(a, 17), pair(b, 17)} <= K:
                    continue
                n = 1 + max(levels[a], levels[b])
                yield (
                    max(n, max(levels.values())),
                    root,
                    steps + [[n, a, b, 17]],
                    coords + [pair(a, 17), pair(b, 17)],
                )

    def search():
        for root in faces:
            if all(pair(*e) in K for e in side(root)):
                yield from plan(root)

    h, r, order, coords = min(search())
    assert len(coords) == len(set(coords)) == 39 and set(coords) <= K
    assert len(order) == 18 and set(r) | {k for _, i, j, k in order} == set(range(21))
    for _, a, b, k in order:
        assert any(k in f and (a, b) in side(f) for f in faces)
    result = {"root": r, "steps": order, "coordinates": coords}
    from flint import arb as A, ctx

    ctx.prec = 448
    sys.path.insert(1, str(tree / "advance/final"))
    import reconstruct as R

    R.chart = result
    X = [
        R.norm(list(map(A, map(int, row.split()))))
        for row in (tree / "local/reference.txt").read_text().splitlines()
    ]
    Y = R.reconstruct([R.dot(X[a], X[b]) for a, b in coords])
    assert all(abs(R.dot(Y[a], Y[b]) - R.dot(X[a], X[b])) < A("1e-95") for a, b in pairs)
    print("PASS 39 actual contact inputs recover the reference table to 1e-95, maximum depth", h)
    return result
