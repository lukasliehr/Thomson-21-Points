"""Step 2.7. Intervals for the 210 products of a minimizer with one of the 25 completions.

    python3 cases.py        compares with cases.json, --write writes the file

cases.json contains for each completion the graph6 record, the 38 faces, the 57 edges with the opposite pairs and the
two faces of each edge, the edges that can be weak and those that can be retained diagonals of a crossing (weak.py), and
the intervals [l, h) in millionths in the lexicographic order of the pairs, which mean l <= t < h."""
import json
import sys
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'kernels'))
from graphs import pairs, triangulation

if not __debug__:
    raise RuntimeError('Assertions required')
M = 10**6


def bounds(a, u, v):
    """Step 1.10 for a pair that is no edge, by its common neighbours. The graph R has no pentagon (step 2.6)."""
    common = sorted(a[u] & a[v])
    c = len(common)
    if not c:
        return -M, 20000
    inner = [len(a[x] & set(common)) for x in common]  # neighbours among the common neighbours
    adjacent, isolated = sum(inner) // 2, inner.count(0)
    assert c <= 4 and isolated < 3
    span = 2 * (c - 1) - adjacent
    top = 545800
    low = (2 * c * c * 299272**2) // (c * M + 2 * adjacent * 791500 + (c * (c - 1) - 2 * adjacent) * top) - M
    if adjacent:
        low = max(low, -696000)
    else:
        top = min(top, 440000)
    if isolated:
        top = min(top, (388000, 334000)[isolated - 1])
    if c >= 3:
        top = min(top, 485000)
    if c == 4:
        top = min(top, 400000)
    for k, v in ((2, -730000), (3, -454000), (4, 230000)):
        if span >= k:
            low = max(low, v)
    return low, top


def case(record, weak, marked):
    a, edges, faces, opposite = triangulation(record)
    crossing = {opposite[k] for k in marked}
    contact = [set(v) for v in a]  # points that can be in contact
    for u, v in crossing:
        contact[u].add(v)
        contact[v].add(u)
    lower = {e: 299272 if k in weak else 440000 for k, e in enumerate(edges)}
    upper = {e: 791500 if e in lower else 545800 if e in crossing else 440000 for e in pairs}
    intervals = []
    for u, v in pairs:
        if (u, v) in lower:
            intervals.append([lower[u, v], upper[u, v]])
            continue
        low, high = bounds(a, u, v)
        high = min(high, upper[u, v])
        if not contact[u] & contact[v]:
            high = min(high, 20000)
        common = sorted(a[u] & a[v])
        if common:  # Cauchy-Schwarz with the sum of all common neighbours
            d = len(common) * M + 2 * sum(upper[e] for e in combinations(common, 2))
            l = sum(lower[tuple(sorted((x, k)))] for k in common for x in (u, v))
            low = max(low, l * l // (2 * d) - M)
        assert low <= high
        intervals.append([low, high])
    return dict(record=record, edges=edges, opposite=opposite, faces=[f for f in combinations(range(21), 3) if all(y in a[x] for x, y in combinations(f, 2))],
                incident_faces=[[i for i, f in enumerate(faces) if k in f] for k in range(57)], weak=weak, marked=marked, intervals=intervals)


def main():
    path = here / 'cases.json'
    old = json.loads(path.read_text())
    assert len(old['cases']) == 25
    text = json.dumps(dict(scale=M, cases=[case(c['record'], c['weak'], c['marked']) for c in old['cases']]), separators=(',', ':')) + '\n'
    if '--write' in sys.argv:
        path.write_text(text)
    assert path.read_text() == text
    # A test that is not part of the proof: the products of the candidate lie in the intervals of the completion 8.
    label = [20, 17, 11, 12, 19, 18, 7, 6, 8, 10, 14, 5, 13, 4, 9, 15, 0, 1, 16, 3, 2]
    X = [[int(v) for v in line.split()] for line in (here / '../minimizer/reference.txt').read_text().splitlines()]
    norm = [sum(v * v for v in x)**.5 for x in X]
    box = dict(zip(pairs, json.loads(text)['cases'][8]['intervals']))
    for i, k in pairs:
        l, h = box[tuple(sorted((label[i], label[k])))]
        assert l < M * sum(u * v for u, v in zip(X[i], X[k])) / norm[i] / norm[k] < h
    print('PASS intervals of 25 completions')


if __name__ == '__main__':
    main()
