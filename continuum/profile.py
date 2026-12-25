"""Recompute the strongest discrete conclusions on the surviving contact patterns."""

from collections import Counter
import json, sys
from contacts import inputs, images, here, pairs
from itertools import combinations
from export import orient


def plane_map(d, row):
    t = set(d.edges)
    removed = {x if x in t else d.edges[d.inc[x][0]] for x in row}
    R = {pairs[x] for x in t - removed}
    G = {pairs[x] for x in t ^ set(row)}
    adj = [0] * 21
    for i, k in R:
        adj[i] |= 1 << k
        adj[k] |= 1 << i
    ds = [v.bit_count() for v in adj]
    assert set(ds) <= {4, 5, 6} and ds.count(4) <= 3
    # Every deletion of three vertices leaves a connected graph.
    for i, j, k in combinations(range(21), 3):
        live = ((1 << 21) - 1) ^ ((1 << i) | (1 << j) | (1 << k))
        frontier = live & -live
        unseen = live ^ frontier
        while frontier:
            first = frontier & -frontier
            new = adj[first.bit_length() - 1] & unseen
            unseen ^= new
            frontier = (frontier ^ first) | new
        assert unseen == 0
    return R, G


def rotations(d):
    E = {pairs[t] for t in d.edges}
    root = min((i, j, k) for i, j, k in combinations(range(21), 3) if {(i, j), (i, k), (j, k)} <= E)
    dirs = orient(E, root)
    next_edge = [{} for _ in range(21)]
    for i, j, k in dirs.values():
        for u, v, w in [(i, j, k), (j, k, i), (k, i, j)]:
            next_edge[u][v] = w
    cycles = []
    for i, row in enumerate(next_edge):
        a = [min(row)]
        while row[a[-1]] != a[0]:
            a.append(row[a[-1]])
            assert len(a) <= len(row)
        assert sorted(a) == sorted(d.a[i])
        cycles.append(a)
    return cycles


def map_codes(rot, R, G):
    # Number each rooted map by traversal. The codes include all rows, not a hash.
    links = [[k for k in row if tuple(sorted((i, k))) in R] for i, row in enumerate(rot)]

    def code(root, second, sign):
        order = [root]
        entry = {root: second}
        for v in order:
            row = links[v]
            pos = row.index(entry[v])
            for k in range(len(row)):
                u = row[(pos + sign * k) % len(row)]
                if u not in entry:
                    entry[u] = v
                    order.append(u)
        assert sorted(order) == list(range(21))
        inverse = [order.index(v) for v in range(21)]

        def graph(g):
            return tuple(
                sorted(21 * min(inverse[i], inverse[k]) + max(inverse[i], inverse[k]) for i, k in g)
            )

        return graph(R), graph(G), tuple(order)

    return min(code(i, k, sign) for i in range(21) for k in links[i] for sign in [1, -1])


def profile():
    stored = json.loads((here / "open_patterns.json").read_text())
    all_profiles = Counter()
    codes = {}
    for j, (d, b, keys) in inputs().items():
        item = stored[str(j)]
        keep = set()
        rot = rotations(d)
        for index, row in enumerate(item["changes"]):
            S = tuple(row)
            R, G = plane_map(d, S)
            r, g, order = map_codes(rot, R, G)

            def original(edges):
                return {tuple(sorted((order[k // 21], order[k % 21]))) for k in edges}

            assert original(r) == R and original(g) == G
            codes.setdefault((r, g), []).append([j, index, order])
            assert all(t in keys for t in S)
            orb = images(d, b, S)
            assert keep.isdisjoint(orb)
            keep.update(orb)
        assert len(keep) == item["labelled_count"]
        group = Counter()
        for S in keep:
            g = set(d.edges) ^ set(S)
            w = len(set(d.edges) - g)
            marks = len(g - set(d.edges))
            deg = [sum(i in pairs[t] for t in g) for i in range(21)]
            assert set(deg) <= {4, 5, 6} and deg.count(4) <= 3
            assert w + 2 * marks <= 5
            if len(S) == 5:
                assert j == 3 and marks == 0
            group[w, marks, deg.count(4)] += 1
        print(
            j,
            "labelled",
            sum(group.values()),
            "representatives",
            len(item["changes"]),
            "max W+M",
            max(w + m for w, m, _ in group),
            "max marks",
            max(m for w, m, _ in group),
            "max n4",
            max(v for w, m, v in group),
        )
        all_profiles.update(group)
    print("PASS 4-connectivity of every R, with all degrees 4 to 6 and at most three fours")
    print("Distinct plane map codes", len({a for a, b in codes}), "with markings", len(codes))
    maps = [
        {"R": [divmod(k, 21) for k in r], "G": [divmod(k, 21) for k in g], "members": codes[r, g]}
        for r, g in sorted(codes)
    ]
    text = json.dumps(maps, separators=(",", ":")) + "\n"
    filename = here / "maps.json"
    if "--save" in sys.argv:
        filename.write_text(text)
    else:
        assert text == filename.read_text()
    print("Counts by W, M, number of degree-four vertices")
    for key, value in sorted(all_profiles.items()):
        print(*key, value)
    print(
        "Contact range",
        min(57 - w + m for w, m, _ in all_profiles),
        max(57 - w + m for w, m, _ in all_profiles),
    )
    print(
        "All degrees 4 to 6. Total labelled",
        sum(all_profiles.values()),
        "representatives",
        sum(len(it["changes"]) for it in stored.values()),
    )


if __name__ == "__main__":
    profile()
