"""Main-label subdomains and the additional small-spoke condition."""

from pathlib import Path
import sys, json

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st
from core.states import slot, pairs, ta
from crown59 import domains as crown
from collections import defaultdict

old = json.loads((tree / "flux/live.json").read_text())
removed = {(3, 155), (8, 70)}
live = {(int(j), i) for j, items in old["surviving_indices"].items() for i in items} - removed


def labels():
    roots = st.latest()
    d = defaultdict(list)
    for row in json.loads((here / "regions.json").read_text()):
        d[8, row["index"]].append(row["intervals"])
    for j, i, rows in crown.rows:
        for path, b in rows:
            d[j, i].append(crown.tighten(b))
    assert {k: len(v) for k, v in d.items()} == {(8, 71): 21, (8, 72): 19, (3, 77): 6, (8, 23): 54}
    for j, i in sorted(live):
        for u, b in enumerate(d.get((j, i), [roots[j, i]])):
            if b is None:
                continue
            yield j, i, u, b


def original(j, i, b):
    P = ta.rec[j, i]["to_record"]
    out = [None] * 210
    for (x, y), z in zip(pairs, b, strict=True):
        out[slot(P[x], P[y])] = z.copy()
    return out


def gate(b, h):
    u = [z.copy() for z in b]
    for e in ta.orbits[7]:
        u[slot(*e)][0] = max(u[slot(*e)][0], 609000)
    for e in ta.orbits[5]:
        u[slot(*e)][0] = max(u[slot(*e)][0], 641000)
    p = slot(*ta.orbits[8][h])
    u[p][1] = min(559000, u[p][1])
    return u if all(l < r for l, r in u) else None


def gated():
    for j, i, k, b in labels():
        for h in range(4):
            q = gate(b, h)
            if q is None:
                continue
            c = original(j, i, q)
            if ta.data[j][0].refine(c):
                yield (j, i, k, h), c
