"""Necessary restrictions on intervals [lo,hi) in millionths."""

from kernel import *
import math

sys.path.insert(1, str(tree / "advance/change"))
import orbits

M = 10**6


def constants():
    # Obtuse or right three-contact triangle, vertices of its product simplex.
    H = 806**2
    for a, b, c in [(440000, 648500, 791500), (440000, 791500, 791500), (583000, 791500, 791500)]:
        r, x, y, z = M - H, a - H, b - H, c - H
        assert r > max(map(abs, [x, y, z])) and r**3 + 2 * x * y * z > r * (x * x + y * y + z * z)
    # A ray in a face sector is within arccos(.46) of one of its sides.
    assert 10000 * H * (M - 791500) > 46**2 * (M - H) * (M + 791500)
    assert 100**2 * (M * M - 791500**2) > 61**2 * M * M
    assert 10000 * (100 - 9) > 95**2 * 100
    assert 95 * 61 * 46 - 300 * 7915 // 10 > 20000
    assert 720000 > H and (720000 * M - 791500**2) * (720000 - H) > H * (791500 - 720000) ** 2


class Domain(Box):
    def __init__(self, j):
        super().__init__(j)
        self.mark = F["cases"][j]["marked"]
        self.inc = [[] for _ in range(210)]
        self.hinges = []
        for e, (t, q) in enumerate(zip(self.edges, self.opp)):
            u, v = pairs[t]
            a, b = pairs[q]
            sides = (slot(u, a), slot(v, a), slot(u, b), slot(v, b))
            self.hinges.append((t, q, sides))
            if e in self.mark:
                self.inc[q].append(e)
        self.cs = []
        for t, (i, k) in enumerate(pairs):
            if k in self.a[i]:
                continue
            c = self.a[i] & self.a[k]
            if not c and all(not self.a[l] & self.a[k] for l in self.a[i]):
                self.root[t][1] = min(-300000, self.root[t][1])
            for m in range(1, len(c) + 1):
                for sub in combinations(sorted(c), m):
                    links = [slot(u, v) for u, v in combinations(sub, 2)]
                    ids = [slot(q, l) for q in (i, k) for l in sub]
                    self.cs.append((t, m, ids, links))
        self.perms = []
        for action in orbits.actions(self.row):
            perm = []
            for i in range(21):
                image = set(range(21))
                for e, t in enumerate(self.edges):
                    if i in pairs[t]:
                        image.intersection_update(pairs[self.edges[action[e]]])
                assert len(image) == 1
                perm.append(image.pop())
            assert sorted(perm) == list(range(21))
            f = [slot(perm[i], perm[k]) for i, k in pairs]
            assert set(f[t] for t in self.edges) == set(self.edges)
            self.perms.append(f)
        assert list(range(210)) in self.perms
        self.orbits = [sorted({f[t] for f in self.perms}) for t in range(210)]
        assert self.refine(self.root)

    def refine(self, b):
        for sweep in range(6):
            old = sum(h - l for l, h in b)
            for t, m, ids, links in self.cs:
                x = sum(b[k][0] for k in ids)
                d = m * M + 2 * sum(b[k][1] for k in links)
                if d <= 0:
                    return False
                b[t][0] = max(b[t][0], x * x // (2 * d) - M)
            for t, q, (i, k, j, l) in self.hinges:
                P = (b[t][1] + M + 1) // 2
                H = 806**2
                if P < H:
                    return False
                floor = max(
                    2 * H - 2 * (math.isqrt((P - H) * (M - H)) + 1),
                    880000 if b[t][1] <= 440000 else 739272,
                )
                y = max(floor, b[i][0] + b[k][0]) + max(floor, b[j][0] + b[l][0])
                b[q][0] = max(b[q][0], y * y // (8 * P) - M)
                if b[t][1] <= 440000:
                    for m in [i, k, j, l]:
                        b[m][0] = max(b[m][0], 440000)
                # Each side is bounded below using the other upper endpoint.
                for u, v in [(i, k), (j, l)]:
                    b[u][0] = max(b[u][0], floor - b[v][1])
                    b[v][0] = max(b[v][0], floor - b[u][1])
            for q, ind in enumerate(self.inc):
                if not ind or b[q][1] <= 440000:
                    continue
                allowed = [
                    self.hinges[e]
                    for e in ind
                    if b[self.edges[e]][1] > max(440000, b[q][0])
                    and b[self.edges[e]][0] < 659400
                    and all(b[z][1] > 440000 for z in self.hinges[e][2])
                ]
                b[q][1] = min(b[q][1], max([440000] + [b[t][1] for t, _, _ in allowed]))
                if b[q][0] >= 440000 and len(allowed) == 1:
                    t, _, sides = allowed[0]
                    b[t][0] = max(b[t][0], b[q][0])
                    b[t][1] = min(b[t][1], 659400)
                    for m in sides:
                        b[m][0] = max(b[m][0], 440000)
            if any(l >= h for l, h in b):
                return False
            if old == sum(h - l for l, h in b):
                break
        return True

    def child(self, b, t, k, v, transfer=False):
        assert 0 <= t < 210 and k in (0, 1) and b[t][0] < v < b[t][1]
        new = [q.copy() for q in b]
        for j in self.orbits[t] if transfer else [t]:
            new[j][k] = (min if k else max)(new[j][k], v)
        return new if self.refine(new) else None


constants()
