"""Classify all eight completions after putting the adjacent pair on H-C."""

from collections import Counter, defaultdict
from itertools import product

if __package__:
    from . import compare as cv
else:
    import compare as cv
from coupled.topology import degrees, canonical
from core.states import slot, ta


def compute():
    H = set(map(tuple, ta.chart["edges"]))
    assert len(H) == 54 and ta.C <= H
    known = {canonical(set(ta.data[j][0].edges)): j for j in (3, 7, 8)}
    codes = defaultdict(list)
    for bits in product(range(2), repeat=3):
        extra = {tuple(p[a]) for p, a in zip(ta.chart["choices"], bits, strict=True)}
        edges = {slot(*e) for e in H | extra}
        codes[canonical(edges)].append("".join(map(str, bits)))
    assert set(known) == set(codes) and len(codes) == 3
    rows = []
    for c, words in codes.items():
        degree = dict(sorted(Counter(degrees(c)).items()))
        assert min(degree) >= 4 and max(degree) <= 6 and degree.get(4, 0) <= 1
        print("Graph", known[c], "degrees", degree, "words", words)
        rows.append(dict(code=c, words=words, family=known[c], degrees=degree))
    return rows
