"""Derive incidence restrictions and compare every selection of quadrilateral diagonals."""

from collections import Counter
import itertools, json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from prune.profile_after import graphs
from contacts import inputs, pairs, images, slot


def degrees(E):
    val = [0] * 21
    for t in E:
        for i in pairs[t]:
            val[i] += 1
    return val


def canonical(E):
    # For each ordered starting edge and choice of third vertex walk
    # the triangles, labelling the opposite vertex on its first encounter.
    adj = [set() for _ in range(21)]
    for t in E:
        a, b = pairs[t]
        adj[a].add(b)
        adj[b].add(a)
    assert len(E) == 57 and all(len(adj[a] & adj[b]) == 2 for a, b in map(pairs.__getitem__, E))
    deg = list(map(len, adj))
    best = min((deg[a], deg[b], deg[c]) for a in range(21) for b in adj[a] for c in adj[a] & adj[b])

    def code(a, b, c):
        found = {a: 0, b: 1, c: 2}
        queue = [(a, b, c)]
        used = set()
        for u, v, w in queue:
            for x, y, z in [(u, v, w), (v, w, u), (w, u, v)]:
                t = slot(x, y)
                if t in used:
                    continue
                used.add(t)
                (k,) = (adj[x] & adj[y]) - {z}
                if k not in found:
                    found[k] = len(found)
                queue.append((y, x, k))
        assert len(found) == 21 and used == E
        return tuple(sorted(slot(found[u], found[v]) for u, v in map(pairs.__getitem__, E)))

    return min(
        code(a, b, c)
        for a in range(21)
        for b in adj[a]
        for c in adj[a] & adj[b]
        if (deg[a], deg[b], deg[c]) == best
    )


def analyze(live):
    data = inputs()
    active = json.loads((tree / "continuum/open_patterns.json").read_text())
    maps = json.loads((tree / "continuum/maps.json").read_text())
    codes = {(j, i): k for k, m in enumerate(maps) for j, i, p in m["members"]}
    distribution = Counter()
    triples = Counter()
    selections = Counter()
    witnesses = {}
    count = 0
    for j, (d, b, _) in data.items():
        for i in live[str(j)]:
            s = tuple(active[str(j)]["changes"][i])
            for U in images(d, b, s):
                R, G, (w, m, r, g) = graphs(d, U)
                n = w + m
                assert len(U) == n <= 3 and len(G) >= 54
                links = [d.edges.index(t) if t in d.edges else d.inc[t][0] for t in U]
                hinges = [d.hinges[k] for k in links]
                diags = [(t, q) for t, q, _ in hinges]
                V = [set(pairs[t] + pairs[q]) for t, q in diags]
                fours = {k for k, h in enumerate(degrees(R)) if h == 4}
                intersections = [x & y for x, y in itertools.combinations(V, 2) if x & y]
                assert len(intersections) <= 1
                distribution[n, r, sum(map(len, intersections))] += 1
                if r == 2:
                    assert intersections == [fours] and slot(*fours) in R
                else:
                    assert not intersections
                if n == 3:
                    assert r == 2
                    (single,) = (q for q in V if not q.intersection(fours))
                    assert all(degrees(R)[k] == degrees(G)[k] == 5 for k in single)
                    triples[codes[j, i]] += 1
                for choice in itertools.product(*diags):
                    H = R | set(choice)
                    deg = degrees(H)
                    assert len(H) == 57 and min(deg) >= 4 and max(deg) <= 6 and deg.count(4) <= 1
                    count += 1
                    if U == s:
                        key = canonical(H)
                        selections[key] += 1
                        witnesses.setdefault(key, [j, i, list(choice)])
    print("PASS all", count, "diagonal choices, degrees 4 to 6, at most one four")
    print(
        "Labelled counts by number of quadrilaterals, degree-four vertices in R and intersection size",
        sorted(distribution.items()),
    )
    print("Map codes on three quadrilaterals", sorted(triples.items()))
    print("Triangulation edge lists after relabelling", len(selections))
    return {
        "incidences": [[*k, t] for k, t in sorted(distribution.items())],
        "triples": sorted(triples.items()),
        "selections": count,
        "triangulations": [[list(k), witnesses[k], selections[k]] for k in sorted(selections)],
    }
