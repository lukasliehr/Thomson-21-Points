"""List the individual surviving spoke possibilities and hull graph types."""

import json
import sys
import itertools
from collections import Counter
from functools import lru_cache

from hull import tasks, here, original_rows, slot_key
from kernel import slot, pairs
from frame.audit import load
from coupled.topology import degrees, canonical

diagonals = [
    [(0, 2), (1, 5)],
    [(6, 7), (10, 17)],
    [(6, 20), (8, 17)],
    [(7, 16), (11, 17)],
    [(16, 20), (17, 19)],
]


@lru_cache(None)
def label(edges):
    adj = [set() for _ in range(21)]
    for k in edges:
        a, b = pairs[k]
        adj[a].add(b)
        adj[b].add(a)
    if any(len(adj[a] & adj[b]) != 2 for a, b in map(pairs.__getitem__, edges)):
        return None
    return canonical(edges)


def atlas():
    proof = load()
    excluded = set(proof["single"]) | set(proof["narrow"])
    rows = []
    summary = Counter()
    seen = Counter()
    full = set()
    retained = set()
    for j, i, d, b, slots, cand in original_rows():
        choices = []
        for e, t, u in cand:
            if e not in tasks.S:
                continue
            key, _ = slot_key(d, [t])
            if (0, *key) in excluded:
                continue
            opp = pairs[slots.index(u)]
            assert set(opp) == {x for x in range(21) if x not in e and
                                all(tuple(sorted((x, v))) in tasks.C for v in e)}
            choices.append([list(e), list(opp), key[1]])
            seen[j, key[1], e] += 1
        words = []
        for bits in itertools.product((0, 1), repeat=5):
            extra = {diagonals[k][v] for k, v in enumerate(bits)}
            if not all(b[slot(*e)][1] > 299272 for e in extra):
                continue
            # Every omitted uncrossed contact has product < .4498. Its
            # replacement has product > .4268.
            if any(b[slot(*e)][0] >= 440000 and b[slot(*f)][1] <= 440000 and
                   (b[slot(*e)][0] >= 449800 or b[slot(*f)][1] <= 426800)
                   for k, v in enumerate(bits) for e, f in [(diagonals[k][1-v], diagonals[k][v])]):
                continue
            words.append("".join(map(str, bits)))
            E = {slot(*e) for e in tasks.C | extra}
            assert len(E) == 57
            for change in [None] + choices:
                if change is not None:
                    e, f, _ = change
                    F = E - {slot(*e)} | {slot(*f)}
                else:
                    F = E
                assert len(F) == 57
                deg = degrees(F)
                if min(deg) < 4 or max(deg) > 8:
                    continue
                z = label(frozenset(F))
                if z is None:
                    continue
                full.add(z)
                if change is None:
                    retained.add(z)
        summary[j, len(choices)] += 1
        rows.append(dict(case=j, index=i, possible_omissions=choices, hull_words=words))
    print("Counts per family and number of possible individually omitted spokes", sorted(summary.items()))
    print("Remaining row-spoke possibilities", sum(seen.values()))
    for j in [3, 7, 8]:
        print("Case", j, "remaining record slots and spokes")
        for t in sorted({t for u, t, e in seen if j == u}):
            print(t, [(e, n) for (u, a, e), n in sorted(seen.items()) if (u, a) == (j, t)])
    print("Hull graph upper counts", len(full), "including", len(retained), "with C intact")
    return dict(diagonals=diagonals, rows=rows, hull_codes=sorted(full))


if __name__ == "__main__":
    text = json.dumps(atlas(), separators=(",", ":")) + "\n"
    dest = here / "atlas.json"
    if "--save" in sys.argv:
        dest.write_text(text)
    else:
        assert dest.read_text() == text
