"""Step 2.6. Which edges of the 25 completions can be weak or retained diagonals of crossings, and no pentagon.

    python3 weak.py        after kernels/build.sh family; about two minutes with 8 workers

weak.xz contains vectors of 1334 integers for kernels/family_faces.cpp.
    weak        two lists of [case, edge, x]: the edge and its images under symmetries are contacts. The second list
                uses the result of the first
    crossings   [case, edge, x]: the edge and its images are no retained diagonals of a crossing
    pentagons   [case, e, k, [x, ...]]: the edges e and k of a common face are not both weak
    last        the same for the last four pairs, where also crossings in other places are excluded
The remaining possibilities are the lists weak and marked in cases.json. The number of an edge is its position in the
lexicographic list of the 57 edges."""
import ctypes as ct
import itertools
import json
import lzma
import multiprocessing as mp
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import several
from graphs import edge_symmetries, slot, triangulation
from price import excluded

here = Path(__file__).resolve().parent
CASES = json.loads((here / 'cases.json').read_text())['cases']
RECORDS = [c['record'] for c in CASES]
GRAPHS = [triangulation(r) for r in RECORDS]
SYMMETRIES = [edge_symmetries(r) for r in RECORDS]


def orbit(j, e):
    return {g[e] for g in SYMMETRIES[j]}


def crossing_edges(j, e):
    """The five edges on the four points of a crossing with the retained diagonal e. They are contacts. None if the
    opposite pair cannot be a contact: it has four common neighbours or an isolated one (step 1.10)."""
    a, edges, _, opposite = GRAPHS[j]
    p, q = opposite[e]
    common = a[p] & a[q]
    if len(common) >= 4 or any(not a[k] & common for k in common):
        return None
    four = {*edges[e], p, q}
    out = [k for k, (u, v) in enumerate(edges) if u in four and v in four]
    assert len(out) == 5
    return out


def check_edge(job):
    kind, j, e, x, contacts = job
    fixed = [int(k in contacts) for k in range(57)]
    if kind == 'weak':
        assert not fixed[e]
        fixed[e] = 2
        several.lib.setmark(-1)
    else:
        for k in crossing_edges(j, e):
            fixed[k] = 1
        several.lib.setmark(e)
    assert excluded(GRAPHS[j][2], [several.bound(RECORDS[j], x)], fixed), (kind, j, e)


def pairs_of_a_face(j, weak):
    """Pairs of edges of a common face that can both be weak, one for each orbit, with the five other edges of the
    three faces. If both are weak, deleting them gives a pentagon with these five edges."""
    a, edges, _, _ = GRAPHS[j]
    out = {}
    for e, k in itertools.combinations(sorted(weak), 2):
        points = set(edges[e] + edges[k])
        if len(points) != 3 or not all(v in a[u] for u, v in itertools.combinations(points, 2)):
            continue
        if min(tuple(sorted((g[e], g[k]))) for g in SYMMETRIES[j]) != (e, k):
            continue
        rim = set()
        for u, v in (edges[e], edges[k]):
            rim |= {edges.index(tuple(sorted((b, z)))) for z in a[u] & a[v] for b in (u, v)}
        rim -= {e, k}
        assert len(rim) == 5
        out[e, k] = sorted(rim)
    return out


def with_pentagon(j, e, k, rim, weak):
    """The status of all edges if e and k are weak: the degrees in the graph R stay at least 3."""
    a, edges, _, _ = GRAPHS[j]
    fixed = [0 if i in weak else 1 for i in range(57)]
    fixed[e] = fixed[k] = 2
    for i in rim:
        fixed[i] = 1
    degree = [len(v) for v in a]
    for i in (e, k):
        for v in edges[i]:
            degree[v] -= 1
    assert min(degree) >= 3
    for i, (u, v) in enumerate(edges):
        if i not in (e, k) and min(degree[u], degree[v]) == 3:
            fixed[i] = 1
    return fixed, degree


def check_pentagon(job):
    j, e, k, rim, weak, marked, vectors = job
    fixed, degree = with_pentagon(j, e, k, rim, weak)
    _, edges, faces, opposite = GRAPHS[j]
    forbidden = [0] * 210
    if marked is not None:  # only listed crossings that do not use e, k or the rim are possible
        possible = {slot(*opposite[i]) for i in marked if i not in (*rim, e, k) and min(degree[v] for v in edges[i]) > 3}
        forbidden = [int(t not in possible) for t in range(210)]
    several.lib.setmark(-1)
    several.lib.setforbid((ct.c_int32 * 210)(*forbidden))
    done = excluded(faces, [several.bound(RECORDS[j], x) for x in vectors], fixed)
    assert done or (marked is not None and fixed.count(2) > 7), (j, e, k)  # at most seven edges are weak


def main():
    begin = time.monotonic()
    data = json.loads(lzma.open(here / 'weak.xz').read())
    several.start()
    contacts, crossings = [set() for _ in CASES], [{e for e in range(57) if crossing_edges(j, e)} for j in range(25)]
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        for kind, rows in [('weak', data['weak'][0]), ('weak', data['weak'][1]), ('crossing', data['crossings'])]:
            list(pool.map(check_edge, [(kind, j, e, x, contacts[j]) for j, e, x in rows]))
            for j, e, _ in rows:
                if kind == 'weak':
                    contacts[j] |= orbit(j, e)
                else:
                    crossings[j] -= orbit(j, e)
        weak = [[e for e in range(57) if e not in contacts[j]] for j in range(25)]
        marked = [sorted(c) for c in crossings]
        assert weak == [c['weak'] for c in CASES] and marked == [c['marked'] for c in CASES]
        left = {}
        for j in range(25):
            a, edges, _, _ = GRAPHS[j]
            for (e, k), rim in pairs_of_a_face(j, weak[j]).items():
                centre, = set(edges[e]) & set(edges[k])
                if len(a[centre]) >= 5:  # otherwise the degree of this point in R would be below 3
                    left[j, e, k] = rim
        jobs = []
        for name in ('pentagons', 'last'):
            for j, e, k, vectors in data[name]:
                jobs.append((j, e, k, left.pop((j, e, k)), weak[j], marked[j] if name == 'last' else None, vectors))
        assert not left
        list(pool.map(check_pentagon, jobs))
    print(f'PASS {sum(map(len, weak))} edges can be weak, {sum(map(len, marked))} can be retained diagonals, no face has two weak '
          f'edges, {len(data["weak"][0]) + len(data["weak"][1]) + len(data["crossings"]) + sum(len(job[6]) for job in jobs)} vectors, '
          f'{time.monotonic() - begin:.0f} s')


if __name__ == '__main__':
    main()
