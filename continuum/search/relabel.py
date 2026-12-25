"""Find reference-centred labellings for the three central records."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from export import *


def images(e, j):
    adj = [{v for v in range(21) if tuple(sorted((u, v))) in e} for u in range(21)]
    other = Domain(j).a

    def sig(a, i):
        return len(a[i]), sorted(len(a[k]) for k in a[i])

    poss = [{k for k in range(21) if sig(adj, i) == sig(other, k)} for i in range(21)]

    def walk(p, avail):
        if not avail:
            yield [p[i] for i in range(21)]
            return
        i = min(
            (i for i in range(21) if i not in p),
            key=lambda l: (-len(adj[l] & p.keys()), len(poss[l] & avail)),
        )
        for k in sorted(poss[i] & avail):
            if all((t in adj[i]) == (x in other[k]) for t, x in p.items()):
                yield from walk({**p, i: k}, avail - {k})

    return list(walk({}, set(range(21))))


if __name__ == "__main__":
    P = F["reference_to_record"]
    actual = edges_for(8, P)
    core = json.loads((tree / "push/core/classes.json").read_text())
    links = [
        [(0, 2), (1, 5)],
        [(6, 7), (10, 17)],
        [(6, 20), (8, 17)],
        [(7, 16), (11, 17)],
        [(16, 20), (17, 19)],
    ]
    fixed = actual - set(sum(links, []))
    orders = {8: [P]}
    for j in [7, 3]:
        orders[j] = []
        for word in core[2 if j == 7 else 1]["masks"]:
            E = fixed | {t[int(a)] for a, t in zip(word, links)}
            for q in images(E, j):
                orders[j].append(q)
    print([(j, len(ps)) for j, ps in orders.items()])
    stats = []
    for a in orders[3]:
        for b in orders[7]:
            e = actual & edges_for(3, a) & edges_for(7, b)
            if len(e) != 55:
                continue
            f = triangles(e)
            missing, h, r, _ = min(order(f, t) for t in f)
            if missing:
                continue
            print(h, r, sorted(actual - e))
            stats.append((h, r, a, b))
    h, r, a, b = min(stats)
    perm = {8: P, 3: a, 7: b}
    print("maps", perm)
    Path("final_maps.json").write_text(json.dumps(perm) + "\n")
