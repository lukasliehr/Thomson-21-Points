"""Pairs of labels and triangulations with 21 vertices, given by graph6 records."""
from itertools import combinations

pairs = list(combinations(range(21), 2))


def slot(i, j):
    a, b = sorted((i, j))
    return (39 - a) * a // 2 + b - 1


assert all(slot(i, j) == t for t, (i, j) in enumerate(pairs))


def adjacency(record):
    """The neighbours of the vertices of a graph6 record with 21 vertices."""
    assert len(record) == 36 and record[0] == 'T'
    a = [set() for _ in range(21)]
    for j in range(21):
        for i in range(j):
            k = j * (j - 1) // 2 + i
            if (ord(record[1 + k // 6]) - 63) >> (5 - k % 6) & 1:
                a[i].add(j)
                a[j].add(i)
    return a


def automorphisms(a):
    """All permutations of the vertices that preserve the graph."""
    def signature(i):
        return len(a[i]), sorted(len(a[j]) for j in a[i])
    classes = [{j for j in range(21) if signature(i) == signature(j)} for i in range(21)]

    def walk(v, used):
        if len(used) == 21:
            p = [v[i] for i in range(21)]
            assert sorted(p) == list(range(21)) and all({p[j] for j in a[i]} == a[p[i]] for i in range(21))
            yield p
            return
        choice, i = min(((classes[i] - used, i) for i in range(21) if i not in v),
                        key=lambda q: (len(q[0]), -len(a[q[1]] & v.keys())))
        for j in sorted(choice):
            if all((k in a[i]) == (z in a[j]) for k, z in v.items()):
                yield from walk({**v, i: j}, used | {j})
    return list(walk({}, set()))


def triangulation(record):
    """Adjacency, the 57 edges, the 38 faces as triples of edges opposite to their vertices, and for each edge the
    pair of its two opposite vertices. Every triangle of the graph is a face, because it is 4-connected."""
    a = adjacency(record)
    edges = [(i, j) for i, j in pairs if j in a[i]]
    number = {e: k for k, e in enumerate(edges)}
    faces = [[number[j, k], number[i, k], number[i, j]] for i, j, k in combinations(range(21), 3)
             if j in a[i] and k in a[i] & a[j]]
    opposite = [tuple(sorted(a[i] & a[j])) for i, j in edges]
    assert len(edges) == 57 and len(faces) == 38 and all(len(q) == 2 and q[1] not in a[q[0]] for q in opposite)
    return a, edges, faces, opposite


def edge_symmetries(record):
    """The automorphisms as permutations of the 57 edges."""
    a, edges, _, _ = triangulation(record)
    number = {e: k for k, e in enumerate(edges)}
    return [[number[tuple(sorted((p[i], p[j])))] for i, j in edges] for p in automorphisms(a)]


def canonical(record):
    """A code that is equal for two triangulations if and only if one is a relabelling of the other. From a directed
    edge and one of its two faces the triangles are visited in a fixed order, and the vertices are numbered when they
    appear. The code is the least edge list over all starts with the least triple of degrees."""
    a = adjacency(record)
    edges = {(i, j) for i, j in pairs if j in a[i]}
    degree = [len(v) for v in a]
    starts = [(x, y, z) for x in range(21) for y in a[x] for z in a[x] & a[y]]
    least = min(tuple(degree[v] for v in w) for w in starts)

    def code(start):
        number, queue, used = {v: k for k, v in enumerate(start)}, [start], set()
        for u, v, w in queue:
            for x, y, z in ((u, v, w), (v, w, u), (w, u, v)):
                e = (min(x, y), max(x, y))
                if e not in used:
                    used.add(e)
                    k, = (a[x] & a[y]) - {z}
                    number.setdefault(k, len(number))
                    queue.append((y, x, k))
        assert len(number) == 21 and used == edges
        return tuple(sorted(tuple(sorted((number[i], number[j]))) for i, j in edges))
    return min(code(w) for w in starts if tuple(degree[v] for v in w) == least)
