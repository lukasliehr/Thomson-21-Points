"""Step 3.4. The possible contact graphs on the completions 3, 7 and 8, up to symmetries: assignments.json.

An assignment is a set S of changes of the triangulation: edges that are weak (t < .44) and pairs opposite to an
edge that are contacts (t >= .44, a crossing). Only pairs whose interval in boxes.json contains .44 can change.
changes.xz      for some sets S the proof that not all changes of S happen at the same time
assignments.xz  for some assignments S the proof that exactly these changes are impossible
All other assignments that satisfy the conditions of steps 1.4, 1.5, 1.6 and 1.9 are listed."""
import json
import sys
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'kernels'))
import leaves as lv
from boxes import CASES, CUT, M, TOP, digest, pairs, slot


def boxes():
    data = json.loads((here / 'boxes.json').read_text())
    return {int(j): (lv.domain(int(j)), b) for j, b in data.items()}


def undecided(b):
    return [t for t, (l, h) in enumerate(b) if l < CUT < h]


def event(d, b, S):
    """The box in which all changes of S happen."""
    c = [r.copy() for r in b]
    for t in S:
        c[t][1 if t in d.edges else 0] = CUT
    return c if d.refine(c) else None


def exact(d, b, S):
    """The box in which exactly the changes S happen. Two points without a common contact have a product
    above .60 if they are in contact and below .02 otherwise (steps 1.2 and 1.10)."""
    c = [r.copy() for r in b]
    contacts = set(d.edges) ^ set(S)
    adj = [set() for _ in range(21)]
    for t, (i, k) in enumerate(pairs):
        if t in contacts:
            adj[i].add(k)
            adj[k].add(i)
            c[t][0] = max(c[t][0], CUT)
        else:
            c[t][1] = min(c[t][1], CUT)
    if not d.refine(c):
        return None
    for t, (i, k) in enumerate(pairs):
        common = adj[i] & adj[k]
        if not common:
            if t in contacts:
                c[t][0] = max(c[t][0], 600000)
            else:
                c[t][1] = min(c[t][1], 20000)
        elif t not in contacts:  # Cauchy-Schwarz with sums of common contacts
            for m in range(1, len(common) + 1):
                for sub in combinations(sorted(common), m):
                    l = sum(c[slot(v, a)][0] for a in sub for v in (i, k))
                    h = m * M + 2 * sum(c[slot(u, v)][1] for u, v in combinations(sub, 2))
                    if h <= 0:
                        return None
                    c[t][0] = max(c[t][0], l * l // (2 * h) - M)
    return c if d.refine(c) else None


def possible(d, b, forbidden):
    """All sets of changes with W + M <= 7, W + 2M <= 10, M <= 5 in disjoint pairs of faces such that the graph R
    has degrees >= 3, the contact graph has degrees 4 to 7 with n_4 + n_7 <= 8, the two points of a crossing pair
    have exactly two common contacts, and no forbidden set is contained."""
    # The present boxes have no edge that must be weak and no crossing that must occur.
    assert all(b[t][1] > CUT for t in d.edges) and all(b[t][0] < CUT for t in range(210) if t not in d.edges)
    options = []
    for e, (t, q, rim) in enumerate(d.hinges):
        faces = sum(1 << l for l in CASES[d.j]['incident_faces'][e])
        if b[t][0] < CUT:
            options.append((t, None, faces))
        if (e in d.mark and b[q][1] > CUT and b[t][0] < 659400 and b[t][1] > max(CUT, b[q][0])
                and all(b[r][1] > CUT for r in rim)):
            options.append((t, q, faces))
    conflicts = [[sum(1 << z for z in row) for row in forbidden if (t if q is None else q) in row] for t, q, _ in options]
    slack = [len(a) - 3 for a in d.a]
    A = [sum(1 << i for i in a) for a in d.a]  # the current contact graph
    marked, found = [], set()

    def go(start, used, w, m, changes):
        h = [a.bit_count() for a in A]
        if (min(h) >= 4 and max(h) <= 7 and h.count(4) + h.count(7) <= 8
                and all((A[u] & A[v]).bit_count() == 2 for u, v in marked)):
            found.add(tuple(t for t in range(210) if changes >> t & 1))
        if w + m == 7 or w + 2 * m == 10:
            return
        for i in range(start, len(options)):
            t, q, faces = options[i]
            bit = 1 << (t if q is None else q)
            if faces & used or any((changes | bit) & z == z for z in conflicts[i]):
                continue
            u, v = pairs[t]
            if not slack[u] or not slack[v]:
                continue
            if q is None:
                a, c = u, v
            else:
                a, c = pairs[q]
                if m == 5 or w + 2 * m >= 9 or A[a] >> c & 1:
                    continue
                marked.append((a, c))
            slack[u] -= 1
            slack[v] -= 1
            A[a] ^= 1 << c
            A[c] ^= 1 << a
            go(i + 1, used | faces, w + (q is None), m + (q is not None), changes | bit)
            A[a] ^= 1 << c
            A[c] ^= 1 << a
            slack[u] += 1
            slack[v] += 1
            if q is not None:
                marked.pop()

    go(0, 0, 0, 0, 0)
    return found


def listed():
    """The assignments of assignments.json with their boxes: {(case, index): (S, box)}."""
    start = boxes()
    out = {}
    for j, rows in json.loads((here / 'assignments.json').read_text()).items():
        d, b = start[int(j)]
        for i, S in enumerate(rows):
            out[int(j), i] = tuple(S), exact(d, b, S)
    return out


def main():
    start, jobs = boxes(), []
    changes, single = lv.load(here / 'changes.xz'), lv.load(here / 'assignments.xz')
    out = {}
    for j, (d, b) in start.items():
        assert max(h for _, h in b) <= TOP
        forbidden = set()
        digest_b, rows = changes[str(j)]
        assert digest_b == digest(b)
        for S, tree in rows:
            assert 2 <= len(S) <= 7 and S == sorted(set(S)) and set(S) <= set(undecided(b))
            c = event(d, b, S)
            assert c is not None
            lv.visit(d, c, tree, jobs)
            forbidden |= d.images(b, S)
        left = possible(d, b, forbidden)
        count = len(left)
        digest_b, rows = single[str(j)]
        assert digest_b == digest(b)
        for S, tree in rows:
            orbit = d.images(b, S)
            assert tuple(S) == min(orbit) and orbit <= left
            lv.visit(d, exact(d, b, S), tree, jobs)
            left -= orbit
        out[j] = sorted({min(d.images(b, S)) for S in left}, key=lambda S: (len(S), S))
        assert all(exact(d, b, S) is not None for S in out[j])
        print(f'completion {j}: {len(forbidden)} impossible combinations, {count} sets of changes, '
              f'{len(left)} after single exclusions, {len(out[j])} up to symmetry', flush=True)
    lv.check(jobs, f'{sum(map(len, out.values()))} contact assignments are left')
    lv.stored(here / 'assignments.json', out)


if __name__ == '__main__':
    main()
