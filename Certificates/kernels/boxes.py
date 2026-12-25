"""Boxes of intervals for the 210 products of a configuration with a given completion.

A completion is one of the 25 triangulations of part2_enumeration/cases.json. A box is a list of 210
pairs [lo, hi) in millionths, in the lexicographic order of the pairs i < j, in the labels of the graph6
record. Domain.refine tightens a box with inequalities that hold for every global minimizer
(AnalyticArguments/part3_contact_graphs.md, "Rules for intervals"). It returns False if the box is empty."""
import hashlib
import json
import math
from itertools import combinations
from pathlib import Path

import numpy as np

from graphs import adjacency, automorphisms, pairs, slot

if not __debug__:
    raise RuntimeError('Assertions required')

M = 10**6
CUT = 440000           # contact threshold
H2 = 806**2            # every plane through a face has distance > .806 from the origin
WEAK = 299272          # lower bound for the edges of a completion, 2 * .806^2 - 1
TOP = 791500           # upper bound for all products
CASES = json.loads((Path(__file__).resolve().parent.parent / 'part2_enumeration/cases.json').read_text())['cases']
assert len(CASES) == 25


def digest(box):
    return hashlib.sha256(np.array(box, '<i4').tobytes()).hexdigest()


def constants():
    """The numbers used in refine."""
    # Section 1.1: the Gram matrix minus .806^2 J is positive definite at the vertices of the domain of all faces with
    # three contacts and an angle >= pi/2 (two of the four vertices differ by a permutation).
    for a, b, c in [(440000, 648500, 791500), (440000, 791500, 791500), (583000, 791500, 791500)]:
        r, x, y, z = M - H2, a - H2, b - H2, c - H2
        assert r > max(map(abs, [x, y, z])) and r**3 + 2 * x * y * z > r * (x * x + y * y + z * z)
    # A direction inside a face at a vertex is within arccos(.46) of one of its two sides.
    assert 10000 * H2 * (M - TOP) > 46**2 * (M - H2) * (M + TOP)
    assert 100**2 * (M * M - TOP**2) > 61**2 * M * M
    assert 10000 * (100 - 9) > 95**2 * 100
    assert 95 * 61 * 46 - 300 * 7915 // 10 > 20000
    assert 720000 > H2 and (720000 * M - TOP**2) * (720000 - H2) > H2 * (TOP - 720000)**2


constants()


class Domain:
    """The box of a completion, the rules for its intervals and its symmetries."""

    def __init__(self, j):
        case = CASES[j]
        self.j, self.record = j, case['record']
        self.root = [t.copy() for t in case['intervals']]
        self.edges = [slot(*e) for e in case['edges']]
        self.opp = [slot(*e) for e in case['opposite']]   # the pair opposite to each edge
        self.faces = [tuple(f) for f in case['faces']]
        self.incident = case['incident_faces']
        self.a = adjacency(self.record)
        assert self.edges == [slot(i, k) for i, k in pairs if k in self.a[i]] and len(self.edges) == 57
        assert self.faces == [f for f in combinations(range(21), 3) if all(k in self.a[i] for i, k in combinations(f, 2))]
        # Type of the pair as in graph.hpp, it determines the table and the largest possible interval.
        self.types = []
        for t, (i, k) in enumerate(pairs):
            c = self.a[i] & self.a[k]
            if t in self.edges:
                self.types.append(18)
            elif t in self.opp:
                self.types.append(1 if any(not self.a[q] & c for q in c) else 9 + len(c))
            else:
                self.types.append(len(c))
        self.mark = case['marked']                        # edges that can be retained diagonals of a crossing
        self.inc = [[] for _ in range(210)]               # for a pair: these edges opposite to it
        self.hinges = []                                  # (edge, opposite pair, the four sides)
        for e, (t, q) in enumerate(zip(self.edges, self.opp)):
            (u, v), (a, b) = pairs[t], pairs[q]
            self.hinges.append((t, q, (slot(u, a), slot(v, a), slot(u, b), slot(v, b))))
            if e in self.mark:
                self.inc[q].append(e)
        self.cs = []                                      # sets of common neighbours, for Cauchy-Schwarz
        for t, (i, k) in enumerate(pairs):
            if k in self.a[i]:
                continue
            c = self.a[i] & self.a[k]
            if not c and all(not self.a[l] & self.a[k] for l in self.a[i]):
                self.root[t][1] = min(-300000, self.root[t][1])
            for m in range(1, len(c) + 1):
                for sub in combinations(sorted(c), m):
                    self.cs.append((t, m, [slot(q, l) for q in (i, k) for l in sub],
                                    [slot(u, v) for u, v in combinations(sub, 2)]))
        # Symmetries of the triangulation as permutations of the 210 slots.
        self.perms = [[slot(p[i], p[k]) for i, k in pairs] for p in automorphisms(self.a)]
        assert list(range(210)) in self.perms and all({f[t] for t in self.edges} == set(self.edges) for f in self.perms)
        self.orbits = [sorted({f[t] for f in self.perms}) for t in range(210)]
        assert self.refine(self.root)

    def refine(self, b):
        """Tightens b in place, in at most six rounds. False if some interval becomes empty."""
        for sweep in range(6):
            old = sum(h - l for l, h in b)
            # Cauchy-Schwarz for x_i + x_k against the sum of common neighbours.
            for t, m, ids, links in self.cs:
                x = sum(b[k][0] for k in ids)
                d = m * M + 2 * sum(b[k][1] for k in links)
                if d <= 0:
                    return False
                b[t][0] = max(b[t][0], x * x // (2 * d) - M)
            # Two faces at an edge t with opposite pair q and sides i, k and j, l.
            for t, q, (i, k, j, l) in self.hinges:
                P = (b[t][1] + M + 1) // 2
                if P < H2:
                    return False
                floor = max(2 * H2 - 2 * (math.isqrt((P - H2) * (M - H2)) + 1),
                            880000 if b[t][1] <= CUT else 739272)
                y = max(floor, b[i][0] + b[k][0]) + max(floor, b[j][0] + b[l][0])
                b[q][0] = max(b[q][0], y * y // (8 * P) - M)
                if b[t][1] <= CUT:                        # the other edges of a face with a weak edge are contacts
                    for m in [i, k, j, l]:
                        b[m][0] = max(b[m][0], CUT)
                for u, v in [(i, k), (j, l)]:
                    b[u][0] = max(b[u][0], floor - b[v][1])
                    b[v][0] = max(b[v][0], floor - b[u][1])
            # A contact q that is no edge crosses an edge t with t >= q, t < .6594 and four contacts as sides.
            for q, ind in enumerate(self.inc):
                if not ind or b[q][1] <= CUT:
                    continue
                allowed = [self.hinges[e] for e in ind
                           if b[self.edges[e]][1] > max(CUT, b[q][0]) and b[self.edges[e]][0] < 659400
                           and all(b[z][1] > CUT for z in self.hinges[e][2])]
                b[q][1] = min(b[q][1], max([CUT] + [b[t][1] for t, _, _ in allowed]))
                if b[q][0] >= CUT and len(allowed) == 1:
                    t, _, sides = allowed[0]
                    b[t][0] = max(b[t][0], b[q][0])
                    b[t][1] = min(b[t][1], 659400)
                    for m in sides:
                        b[m][0] = max(b[m][0], CUT)
            if any(l >= h for l, h in b):
                return False
            if old == sum(h - l for l, h in b):
                break
        return True

    def child(self, b, t, side, v):
        """The part of b with t < v (side 1) or t >= v (side 0), None if it is empty."""
        assert type(t) == type(v) == int and 0 <= t < 210 and side in (0, 1) and b[t][0] < v < b[t][1]
        c = [q.copy() for q in b]
        c[t][side] = v
        return c if self.refine(c) else None

    def children(self, b, t, v):
        """Both parts of b. If the pair t or one of its images under a symmetry of the box has a product
        below v, a relabelling gives t < v. Otherwise t and all these images are >= v."""
        lower = self.child(b, t, 1, v)
        upper = [q.copy() for q in b]
        for g in self.perms:
            if all(b[i] == b[g[i]] for i in range(210)):
                upper[g[t]][0] = v
        assert upper[t][0] == v
        return lower, upper if self.refine(upper) else None

    def images(self, b, S):
        """The images of a set of slots under the symmetries of the box."""
        return {tuple(sorted(g[t] for t in S)) for g in self.perms if all(b[i] == b[g[i]] for i in range(210))}


def hull(boxes):
    """The smallest box that contains all given ones."""
    return [[min(l for l, _ in z), max(h for _, h in z)] for z in zip(*boxes, strict=True)]
