"""Finite deductions after a union of proved exact-contact exclusions."""
from collections import Counter
import json
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / 'continuum'))
from contacts import inputs, images, pairs, slot
import kernel


def graphs(d, changes):
    edges = set(d.edges)
    G = edges ^ set(changes)
    weak = edges - G
    assert all(len(d.inc[t]) == 1 for t in G - edges)
    marks = [d.inc[t][0] for t in G - edges]
    R = (edges & G) - {d.edges[e] for e in marks}
    w, m = len(weak), len(marks)
    assert len(R) == 57 - w - m and len(G) == 57 - w + m

    def degrees(E):
        deg = [0] * 21
        for t in E:
            for v in pairs[t]:
                deg[v] += 1
        assert set(deg) <= {4, 5, 6}
        return deg

    r, g = degrees(R), degrees(G)
    assert r.count(4) <= 2 and g.count(4) <= 2
    assert w + m <= 4 and w + 2 * m <= 5 and m <= 2
    if w + m == 4:
        assert m == 0
    quads = []
    for e in marks + [d.edges.index(t) for t in weak]:
        t, q, rim = d.hinges[e]
        vertices = set(pairs[t] + pairs[q])
        assert len(vertices) == 4 and set(rim) <= R
        quads.append(vertices)
    for v in range(21):
        n = sum(v in quad for quad in quads)
        assert n <= 2 and (r[v] < 6 or n == 0)
        if m:
            assert r[v] + n <= 6
    if m:
        assert g.count(4) == 0 and r.count(4) >= 1
        assert all(g[v] == 5 for quad in quads[m:] for v in quad)
        # The only meeting permitted is along a single edge.
        intersections = [q & u for k, q in enumerate(quads) for u in quads[k+1:] if q & u]
        if r.count(4) == 2:
            fours = {v for v in range(21) if r[v] == 4}
            assert intersections == [fours] and slot(*sorted(fours)) in R
        else:
            assert not intersections
        # A vertex of degree four in the plane graph must gain a contact.
        marked_vertices = {u for e in marks for t in (d.edges[e], d.opp[e]) for u in pairs[t]}
        assert all(i in marked_vertices for i in range(21) if r[i] == 4)
    if w + m == 3 and m:
        fours = {i for i in range(21) if r[i] == 4}
        assert len(fours) == 2
        common = slot(*sorted(fours))
        assert common in R
        joined = []
        separate = []
        for e in marks + [d.edges.index(t) for t in weak]:
            t, u, rim = d.hinges[e]
            quad = set(pairs[t] + pairs[u])
            assert len(quad) == 4 and set(rim) <= R
            if common in rim:
                joined.append(quad)
            else:
                assert t in weak
                separate.append(quad)
        assert len(joined) == 2 and len(separate) == 1
        assert joined[0] & joined[1] == fours
        six = joined[0] | joined[1]
        assert six.isdisjoint(separate[0])
        assert all(r[i] == g[i] == 5 for i in separate[0])
        assert all(slot(u, v) not in G for u in six for v in separate[0])
    if m == 2:
        assert g.count(4) == 0
        t, q, left = d.hinges[marks[0]]
        u, v, right = d.hinges[marks[1]]
        common = set(left) & set(right)
        assert len(common) == 1 and common <= R
        ends = set(pairs[next(iter(common))])
        six = set(pairs[t] + pairs[q] + pairs[u] + pairs[v])
        assert len(six) == 6 and ends <= six
        assert all(g[i] == 6 and r[i] == (4 if i in ends else 5) for i in six)
        for t in weak:
            hole = set(pairs[t] + pairs[d.opp[d.edges.index(t)]])
            assert len(hole) == 4 and not six.intersection(hole)
            assert all(r[i] == g[i] == 5 for i in hole)
            assert all(slot(u, v) not in G for u in hole for v in six)
    return R, G, (w, m, r.count(4), g.count(4))


def profile(excluded):
    """Use original indices throughout. No compact renumbering of the survivors."""
    data = inputs()
    active = json.loads((kernel.here / 'open_patterns.json').read_text())
    assert excluded <= {(j, i) for j in data for i, _ in enumerate(active[str(j)]['changes'])}
    by_case = {}
    all_profiles = Counter()
    codes = json.loads((kernel.here / 'maps.json').read_text())
    labels = {}
    for k, item in enumerate(codes):
        for j, i, p in item['members']:
            assert (j, i) not in labels
            labels[j, i] = (k, p)
    live_codes = set()
    triple = set()
    double = set()
    high = set()
    for j, (d, b, keys) in data.items():
        rec = active[str(j)]
        assert rec['record'].encode() + b'\n' == d.row
        full = set()
        unresolved = []
        counts = Counter()
        for i, s in enumerate(rec['changes']):
            S = tuple(s)
            orb = images(d, b, S)
            assert S == min(orb) and not full.intersection(orb)
            full.update(orb)
            if (j, i) in excluded:
                continue
            unresolved.append(i)
            for U in orb:
                counts[graphs(d, U)[2]] += 1
            R, G, (w, m, _, _) = graphs(d, S)
            k, p = labels[j, i]
            assert sorted(p) == list(range(21))
            for name, edges in [('R', R), ('G', G)]:
                stored = codes[k][name]
                assert len(stored) == len(edges)
                assert {slot(p[a], p[b]) for a, b in stored} == edges
            live_codes.add(k)
            if m and w + m == 3:
                triple.add(k)
            if m == 2:
                double.add(k)
            if w + 2 * m == 5:
                high.add(k)
        assert len(full) == rec['labelled_count']
        by_case[str(j)] = unresolved
        print('Case', j, 'excluded representatives', len(rec['changes']) - len(unresolved),
              'labelled left', sum(counts.values()), 'representatives left', len(unresolved))
        all_profiles.update(counts)
    print('Labelled left', sum(all_profiles.values()), 'representatives left',
          sum(map(len, by_case.values())))
    if all_profiles:
        for i, name in enumerate(('W', 'M', 'n4(R)', 'n4(G)')):
            print('Maximum', name, max(u[i] for u in all_profiles))
        print('Maximum W+M', max(w + m for w, m, r, g in all_profiles))
        print('Maximum W+2M', max(w + 2*m for w, m, r, g in all_profiles))
    map_count = len({tuple(map(tuple, codes[k]['R'])) for k in live_codes})
    print('Remaining R codes', map_count, 'remaining (R,G) codes', len(live_codes))
    assert double <= {92, 96, 145} and high <= {145}
    assert triple <= {145, 146}
    assert codes[145]['R'] == codes[146]['R']
    print('Three quadrilaterals with a mark use map codes', sorted(triple))
    print('Two marks use map codes', sorted(double))
    print('W+2M=5 uses map codes', sorted(high))
    return dict(surviving_indices=by_case,
                counts=[[w, m, r, g, n] for (w, m, r, g), n in sorted(all_profiles.items())],
                map_indices=sorted(live_codes), double_marks=sorted(double), cost_five=sorted(high),
                marked_triples=sorted(triple))


def check_union(excluded):
    """Check all quadrilateral incidences after union with other verified exclusions."""
    data = inputs()
    active = json.loads((kernel.here / 'open_patterns.json').read_text())
    assert excluded <= {(j, i) for j in data for i, _ in enumerate(active[str(j)]['changes'])}
    counts = Counter()
    total = reps = 0
    for j, (d, b, _) in data.items():
        rec = active[str(j)]
        assert rec['record'].encode() + b'\n' == d.row
        full = set()
        for i, changes in enumerate(rec['changes']):
            S = tuple(changes)
            orb = images(d, b, S)
            assert S == min(orb) and full.isdisjoint(orb)
            full.update(orb)
            if (j, i) in excluded:
                continue
            reps += 1
            for U in orb:
                total += 1
                R, _, (w, m, _, _) = graphs(d, U)
                degree = [0] * 21
                touches = [0] * 21
                for t in R:
                    for v in pairs[t]:
                        degree[v] += 1
                for t in U:
                    link = d.edges.index(t) if t in d.edges else d.inc[t][0]
                    e, q, rim = d.hinges[link]
                    assert set(rim) <= R
                    corners = set(pairs[e] + pairs[q])
                    assert len(corners) == 4
                    for v in corners:
                        touches[v] += 1
                assert sum(touches) == 4 * (w + m)
                assert sum(degree) + sum(touches) == 114 + 2 * (w + m)
                for k, n in zip(degree, touches):
                    assert 4 <= k <= k+n <= 6, (j, i, U, k, n)
                    counts[k, n] += 1
    assert sum(counts.values()) == 21 * total
    print('PASS degree in R plus number of incident quadrilaterals at most six,',
          reps, 'representatives,', total, 'labelled assignments')
    print('Vertex counts by degree and quadrilateral incidence', sorted(counts.items()))
    return counts
