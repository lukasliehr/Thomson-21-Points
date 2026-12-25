"""Upper bounds on labelled contact assignments after the continuous cuts."""

from collections import Counter
import json
from domain import Domain, F, pairs, here, slot


def count(j, p, b, forbidden=(), collected=None):
    d = Domain(j)
    intervals = [None] * 210
    for (i, k), row in zip(pairs, b, strict=True):
        intervals[slot(p[i], p[k])] = row
    b = intervals
    # The current domains have no mandatory weak edge or mandatory mark.
    assert all(b[t][1] > 440000 for t in d.edges)
    assert all(b[t][0] < 440000 for t in set(range(210)) - set(d.edges))
    options = []
    for e, (t, q, rim) in enumerate(d.hinges):
        face_mask = sum(1 << l for l in F["cases"][j]["incident_faces"][e])
        if b[t][0] < 440000:
            options.append((t, None, face_mask))
        if (
            e in d.mark
            and b[q][1] > 440000
            and b[t][0] < 659400
            and b[t][1] > max(440000, b[q][0])
            and all(b[r][1] > 440000 for r in rim)
        ):
            options.append((t, q, face_mask))
    slack = [len(a) - 3 for a in d.a]
    # The 21 bitsets always represent the current contact graph.
    A = [sum(1 << i for i in adj) for adj in d.a]
    marked = []
    result = Counter()

    conflicts = [[] for _ in options]
    for row in forbidden:
        for i, (t, q, _) in enumerate(options):
            if (q if q is not None else t) in row:
                conflicts[i].append(sum(1 << z for z in row))

    def visit(start, used, w, m, changes):
        h = [a.bit_count() for a in A]
        if (
            min(h) >= 4
            and max(h) <= 7
            and h.count(4) + h.count(7) <= 8
            and all((A[u] & A[v]).bit_count() == 2 for u, v in marked)
        ):
            result[w, m] += 1
            if collected is not None:
                collected.add(tuple(t for t in range(210) if changes >> t & 1))
        if w + m == 7 or w + 2 * m == 10:
            return
        for i in range(start, len(options)):
            t, q, mask = options[i]
            if mask & used:
                continue
            bit = 1 << (q if q is not None else t)
            if any((changes | bit) & z == z for z in conflicts[i]):
                continue
            u, v = pairs[t]
            if not slack[u] or not slack[v]:
                continue
            if q is None:
                a, c = u, v
            else:
                if m == 5 or w + 2 * m >= 9:
                    continue
                a, c = pairs[q]
                if A[a] >> c & 1:
                    continue
                marked.append((a, c))
            slack[u] -= 1
            slack[v] -= 1
            A[a] ^= 1 << c
            A[c] ^= 1 << a
            visit(i + 1, used | mask, w + (q is None), m + (q is not None), changes | bit)
            A[a] ^= 1 << c
            A[c] ^= 1 << a
            slack[u] += 1
            slack[v] += 1
            if q is not None:
                marked.pop()

    visit(0, 0, 0, 0, 0)
    return sum(t[1] is None for t in options), sum(t[1] is not None for t in options), result


if __name__ == "__main__":
    data = json.loads((here / "remaining.json").read_text())
    total = 0
    bad = json.loads((here / "forbidden.json").read_text())
    for j in [3, 7, 8]:
        w, m, r = count(j, data["permutations"][str(j)], data["intervals"][str(j)], bad[str(j)])
        print(
            j,
            "available weak",
            w,
            "available marked",
            m,
            "assignments",
            sum(r.values()),
            "no changes",
            r[0, 0],
        )
        total += sum(r.values())
    print("Total labelled assignments at most", total)
