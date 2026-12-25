"""Choose a subgraph for the next exact-contact sweep. Numerical search aid only."""

from pathlib import Path
import sys, json, itertools

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from coupled.residual import maps, data, rec, slot, pairs, selection, chart, star, C, label
from coupled.palette import choose, mask, edges
from collections import Counter

build = tree / "coupled/build"
kv = {
    tuple(map(tuple, maps[k]["R"])): k
    for k in json.load(open(tree / "coupled/live.json"))["map_indices"]
}
d = data[8][0]
p = rec["permutations"]["8"]
T = [(a, b) for a, b in pairs if slot(p[a], p[b]) in d.edges]
rows = iter((build / "common.txt").read_text().splitlines())
opts = {}
for _ in kv:
    k, n = map(int, next(rows).split())
    a = []
    for i in range(n):
        key, *P = map(int, next(rows).split())
        a.append((key, P))
    opts[k] = a
names = {(j, i): kv[tuple(map(tuple, maps[label[j, i]]["R"]))] for j, i in selection}
count = Counter(names.values())
opp = []
for a, b in T:
    opp.append(
        sum(
            1 << l
            for l, (x, y) in enumerate(T)
            if len(set([x, y, a, b])) == 3
            and all(tuple(z) in T for z in itertools.combinations(sorted({x, y, a, b}), 2))
        )
    )
reg = {0}
for k in opts:
    reg.update({a | b for a in reg for b, _ in opts[k] if (a | b).bit_count() <= 5})


def valid(z):
    return all(not z & opp[i] for i in range(57) if z >> i & 1) and all(
        sum(k in e for i, e in enumerate(T) if not z >> i & 1) >= 4 for k in range(21)
    )


def attempt(q, budget):
    candidates = []
    for z in reg:
        if z.bit_count() != q or not valid(z):
            continue
        bad = [k for k in opts if not any(z & a == a for a, _ in opts[k])]
        out = sorted(pair for pair, r in names.items() if r in bad)
        if len(out) > budget:
            continue
        Q = [e for i, e in enumerate(T) if z >> i & 1]
        H = set(T) - set(Q)
        words = {}
        keys = {}
        for j, i in selection:
            code = names[j, i]
            if code in bad:
                continue
            k = label[j, i]
            R0 = maps[k]
            m = next(r for u, v, r in R0["members"] if (u, v) == (j, i))
            d = data[j][0]
            options = {}
            for t, p in opts[code]:
                if t & z != t:
                    continue
                P = [m[x] for x in p]
                w = sum(1 << b for b, (u, v) in enumerate(Q) if slot(P[u], P[v]) not in d.edges)
                options[w] = P
            assert options
            words[j, i] = options
            keys[j, i] = {1 << v for v in options}
        keep = min(choose(keys), key=lambda r: (r.bit_count(), r))
        perms = []
        for key, options in words.items():
            j, i = key
            w = min(k for k in options if 1 << k & keep)
            perms.append([j, i, options[w]])
        tally = (
            len(out),
            keep.bit_count(),
            len(C - H),
            len(star - H),
            -sum(e in {(7, 16), (16, 20)} for e in Q),
        )
        candidates.append((tally, Q, out, perms))
    return sorted(candidates)


if __name__ == "__main__":
    for q, b in [(3, 25), (4, 3), (5, 1)]:
        results = attempt(q, b)
        for s, Q, out, perms in results[:4]:
            print(s, Q, out)
        _, Q, out, perms = results[0]
        (here / f"opt{57 - q}.json").write_text(
            json.dumps(dict(deleted=Q, excluded=out, maps=perms), separators=(",", ":")) + "\n"
        )
