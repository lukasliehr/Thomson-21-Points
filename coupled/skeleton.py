"""Verify the common 51-contact plane graph, its face tree and the finite optimality obstruction."""

import itertools, json, sys
from collections import Counter
from pathlib import Path

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from coupled.residual import (
    maps,
    data,
    rec,
    slot,
    pairs,
    selection,
    chart,
    star,
    C,
    active,
    root,
    label,
)
from contacts import images
from prune.profile_after import graphs
from export import orient, sides
from itertools import combinations

V = set(range(21))


def edge(i, j):
    return min(i, j), max(i, j)


def adjacency(E):
    a = [set() for _ in V]
    for i, j in E:
        a[i].add(j)
        a[j].add(i)
    return a


def carries(E, F):
    # Can a permutation send every edge of E to an edge of F?
    a, b = adjacency(E), adjacency(F)
    deg = list(map(len, a))
    other = list(map(len, b))
    candidates = []
    for i in V:
        allowed = set()
        for v in V:
            if other[v] < deg[i]:
                continue
            if all(
                sum(other[j] >= d for j in b[v]) >= sum(deg[j] >= d for j in a[i]) for d in [5, 6]
            ):
                allowed.add(v)
        if not allowed:
            return False
        candidates.append(allowed)
    order = []
    prior = []
    while len(order) < 21:
        j = max(
            V - set(order),
            key=lambda j: (len(a[j].intersection(order)), -len(candidates[j]), deg[j]),
        )
        prior.append(a[j].intersection(order))
        order.append(j)
    p = [None] * 21

    def visit(k, used):
        if k == len(order):
            return True
        i = order[k]
        opts = candidates[i] - used
        for j in prior[k]:
            opts.intersection_update(b[p[j]])
        for v in opts:
            p[i] = v
            if visit(k + 1, used | {v}):
                return True
        return False

    return visit(0, set())


def obstruction(keys):
    assert set([147, 14, 41, 52]) <= keys

    def fixed(k):
        assert maps[k]["R"] == maps[k]["G"]
        return set(map(tuple, maps[k]["G"]))

    A = fixed(147)
    assert len(A) == 54
    pool = [A - set(t) for t in combinations(sorted(A), 2)]
    assert len(pool) == 1431
    for k, target in [(14, 57), (41, 6), (52, 0)]:
        B = fixed(k)
        pool = [g for g in pool if carries(g, B)]
        assert len(pool) == target
        print("PASS 52-edge test after map", k, "retained", len(pool))
    assert not pool


def connectivity(H):
    a = adjacency(H)
    assert min(map(len, a)) == 4
    for size in range(4):
        for rem in combinations(sorted(V), size):
            live = V - set(rem)
            seen = {min(live)}
            while True:
                more = set.union(*(a[x] for x in seen)) & live
                if more <= seen:
                    break
                seen |= more
            assert live == seen


def network(H, F, O):
    def plan(f):
        seq = [f]
        dep = dict.fromkeys(f, 0)
        coords = list(combinations(f, 2))
        steps = []
        for t in seq:
            for g in F:
                if len(set(t) & set(g)) != 2 or len(set(g) - set(dep)) != 1:
                    continue
                (k,) = set(g) - set(dep)
                ((a, b),) = [z for z in sides(O[g]) if k not in z]
                assert edge(a, b) in coords
                dep[k] = 1 + max(dep[a], dep[b])
                seq.append(g)
                steps.append([dep[k], a, b, k])
                coords += [edge(a, k), edge(b, k)]
        return 21 - len(dep), max(dep.values()), seq, steps, coords

    left, h, seq, steps, coords = min(plan(f) for f in F if O[f] == f)
    assert left == 0 and len(seq) == 19
    assert len(set(coords)) == len(coords) == 39 and set(coords) <= H
    chart = dict(root=seq[0], steps=steps, coordinates=coords)
    from flint import arb as A, ctx

    ctx.prec = 448
    sys.path.insert(1, str(tree / "advance/final"))
    import reconstruct as R

    R.chart = chart
    for path in ["local/reference.txt", "bridge/saddle.txt", "push/stationary/second.txt"]:
        X = [
            R.norm(list(map(A, map(int, row.split()))))
            for row in (tree / path).read_text().splitlines()
        ]
        assert all(
            R.dot(R.cross(X[i], X[j]), X[k]) > 0
            for i, j, k in O.values()
            if tuple(sorted((i, j, k))) in F
        )
        Y = R.reconstruct([R.dot(X[a], X[b]) for a, b in coords])
        assert all(abs(R.dot(Y[a], Y[b]) - R.dot(X[a], X[b])) < A("1e-95") for a, b in pairs)
    print("PASS 39 inputs in a tree of 19 common triangles, depth", h, "three centers to 1e-95")
    return chart


def build():
    prop = json.loads((here / "skeleton-input.json").read_text())
    perms = {int(k): v for k, v in prop["maps"].items()}
    assert set(perms) == {label[key] for key in selection}
    p = rec["permutations"]["8"]
    T = {e for e in pairs if slot(*(p[h] for h in e)) in data[8][0].edges}
    deleted = list(map(tuple, prop["deleted"]))
    H = T - set(deleted)
    assert len(deleted) == 6 and len(H) == 51 and len(H & C) == 50
    connectivity(H)
    f = [t for t in combinations(range(21), 3) if set(combinations(t, 2)) <= H]
    o = orient(T, f[0])
    assert len(f) == 26
    a = adjacency(T)
    choices = []
    for e in deleted:
        x, y = e
        u, v = sorted(a[x] & a[y])
        assert all(edge(i, j) in H for i in e for j in (u, v))
        choices.append([e, (u, v)])
    assert len(set(itertools.chain(*choices))) == 12
    dynamic = set()
    rows = []
    code = Counter()
    rset = set()
    gset = set()
    for j, i in sorted(selection):
        k = label[j, i]
        gs = maps[k]
        perm = perms[k]
        assert sorted(perm) == list(range(21))
        (m,) = [z for u, w, z in gs["members"] if (u, w) == (j, i)]
        P = [m[x] for x in perm]
        assert sorted(P) == list(range(21))
        d, b, _ = data[j]
        S = tuple(active[str(j)]["changes"][i])
        R, G, _ = graphs(d, S)
        slots = [slot(P[x], P[y]) for x, y in pairs]

        def transform(edges):
            return {e for e, s in zip(pairs, slots, strict=True) if s in edges}

        A, B, D = map(transform, [R, G, set(d.edges)])
        assert H <= A <= B and A <= D
        assert B - H <= set(itertools.chain(*choices))
        rset.add(tuple(sorted(A)))
        gset.add(tuple(sorted(B)))
        assert all(sum(e in D for e in q) == 1 for q in choices)
        word = "".join("0" if q[0] in D else "1" for q in choices)
        assert D == H | {q[int(t)] for q, t in zip(choices, word, strict=True)}
        sig = "".join(str(int(x in B)) + str(int(y in B)) for x, y in choices)
        for t, q in zip(word, choices, strict=True):
            sides_in_G = [e for e in q if e in B]
            if len(sides_in_G) == 1:
                assert q[int(t)] in A and q[int(t)] in B
            else:
                assert not set(q) & A
        test = orient(D, f[0])
        assert all(test[t] == o[t] for t in f)
        code[word] += 1
        dynamic.update(B - H)
        # Translate the already refined family chart through a verified automorphism.
        sel = selection[j, i]
        g = next(
            g
            for g in d.perms
            if tuple(sorted(g[s] for s in S)) == sel and all(b[t] == b[g[t]] for t in range(210))
        )
        a0 = rec["permutations"][str(j)]
        slots0 = {slot(a0[x], a0[y]): t for t, (x, y) in enumerate(pairs)}
        box = root(j, i)["intervals"]
        translated = [box[slots0[g[t]]] for t in slots]
        assert all(
            (l >= 440000 if e in B else h <= 440000)
            for e, (l, h) in zip(pairs, translated, strict=True)
        )
        rows.append(
            dict(
                case=j,
                index=i,
                map_id=k,
                to_record=P,
                word=word,
                contacts=sig,
                intervals=translated,
            )
        )
    assert len(gset) == 39 and len(rset) == 26 and len(dynamic) == 10 and len(code) == 10
    print("PASS 51 common uncrossed contacts, 4-connected, 26 triangles, 6 quadrilaterals")
    print("Plane graphs", len(rset), "contact graphs", len(gset), "variable pairs", sorted(dynamic))
    print("Triangulation words", sorted(code.items()))
    chart = network(H, f, o)
    obstruction(set(perms))
    return dict(
        edges=sorted(H),
        extra=sorted(dynamic),
        faces=[o[t] for t in f],
        choices=choices,
        reconstruction=chart,
        domains=rows,
    )


if __name__ == "__main__":
    text = json.dumps(build(), separators=(",", ":")) + "\n"
    f = here / "skeleton.json"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text
