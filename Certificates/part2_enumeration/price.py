"""Lower bounds that combine the minima of all faces over the consistent choices of weak edges.

A vector gives a constant part and, for each face and each set of its weak edges (bit k for its k-th edge, three weak
edges are impossible), a lower bound in integers. fixed[e] is 0 if the edge e is undecided, 1 for a contact, 2 for a weak edge.
Prices for the status of an edge are moved between its two faces. Every choice of prices gives a valid bound."""


def single(faces, value, costs, fixed, rounds=5):
    """(True, ...) if one vector excludes all choices that agree with fixed. Otherwise fixed is extended by all
    decisions whose opposite is excluded."""
    rows = [row[:7] for row in costs]
    constant = value - sum(min(row) for row in rows)
    sides = [[] for _ in range(57)]
    for i, edges in enumerate(faces):
        for k, e in enumerate(edges):
            sides[e].append((i, k))
    assert all(len(q) == 2 for q in sides)
    while True:
        allowed = [[j for j in range(7) if all(not fixed[e] or fixed[e] == 1 + (j >> k & 1) for k, e in enumerate(edges))]
                   for edges in faces]
        if any(not m for m in allowed):
            return True, 0
        for _ in range(rounds):
            for e, [(i, k), (j, h)] in enumerate(sides):
                if fixed[e]:
                    continue
                l = [min((rows[g][m] for m in allowed[g] if (m >> s & 1) == a), default=None) for g, s in [(i, k), (j, h)] for a in (0, 1)]
                if None in l:
                    continue
                shift = (l[3] - l[2] - l[1] + l[0]) // 2
                for m in range(7):
                    if m >> k & 1:
                        rows[i][m] += shift
                    if m >> h & 1:
                        rows[j][m] -= shift
        least = [min(row[j] for j in m) for row, m in zip(rows, allowed)]
        bound = constant + sum(least)
        if bound > 0:
            return True, bound
        changed = False
        for e, q in enumerate(sides):
            if fixed[e]:
                continue
            # The increase of the bound if e is a contact, and if it is weak.
            contact, weak = (sum(min((rows[i][j] - least[i] for j in allowed[i] if (j >> k & 1) == a), default=1 << 200) for i, k in q)
                             for a in (0, 1))
            if bound + weak > 0:
                fixed[e] = 1
                changed = True
            if bound + contact > 0:
                fixed[e] = 2
                changed = True
            if bound + min(contact, weak) > 0:
                return True, bound
        if not changed:
            return False, bound


def excluded(faces, vectors, fixed):
    """Applies all vectors in turn until none of them decides a further edge."""
    while True:
        count = fixed.count(0)
        for value, costs in vectors:
            if single(faces, value, costs, fixed)[0]:
                return True
        if fixed.count(0) == count:
            return False
