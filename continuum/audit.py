"""Enumerate all subsets of the uncertain pairs independently of the link recursion."""

import json
from itertools import combinations
from contacts import inputs, patterns, here, pairs


def direct(d, keys, forbidden):
    edges = set(d.edges)
    faces = {}
    for t in keys:
        if t in edges:
            e = d.edges.index(t)
        else:
            (e,) = d.inc[t]
        # Determine incident faces by intersecting the two neighbor rows.
        u, v = pairs[d.edges[e]]
        f = {tuple(sorted((u, v, a))) for a in d.a[u] & d.a[v]}
        assert len(f) == 2
        faces[t] = f
    bad_pairs = set(combinations(keys, 2))
    stop = {tuple(s) for s in forbidden}
    for t, q in list(bad_pairs):
        if not faces[t] & faces[q] and (t, q) not in stop:
            bad_pairs.remove((t, q))
    result = set()
    for n in range(8):
        for S in combinations(keys, n):
            if any(row in bad_pairs for row in combinations(S, 2)):
                continue
            add = set(S) - edges
            if len(add) > 5 or n + len(add) > 10:
                continue
            if any(s in stop for k in range(3, n + 1) for s in combinations(S, k)):
                continue
            erasures = {t if t in edges else d.edges[d.inc[t][0]] for t in S}
            if min(sum(i in pairs[t] for t in edges - erasures) for i in range(21)) < 3:
                continue
            a = [set() for _ in range(21)]
            for t in edges ^ set(S):
                u, v = pairs[t]
                a[u].add(v)
                a[v].add(u)
            degrees = list(map(len, a))
            if min(degrees) < 4 or max(degrees) > 7 or degrees.count(4) + degrees.count(7) > 8:
                continue
            if any(len(a[pairs[t][0]] & a[pairs[t][1]]) != 2 for t in add):
                continue
            result.add(S)
    return result


if __name__ == "__main__":
    expected = patterns()
    bad = json.loads((here / "forbidden.json").read_text())
    for j, (d, b, keys) in inputs().items():
        result = direct(d, keys, bad[str(j)])
        assert expected[j] == result
        print("PASS case", j, "direct subset enumeration", len(result))
