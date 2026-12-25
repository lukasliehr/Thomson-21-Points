"""Step 1.10. Two points without a common neighbour in the completion have a product below .02.
AnalyticArguments/part1_minimizers.md, Section 10.4. Products are integers in units of 10^-9, and none is negative."""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions required')
ONE, LOW, A, B = 10**9, 20_000_000, 440_000_000, 791_500_000
CONTACT = (A, B)
OMITTED = (A, 2 * B - ONE)  # an omitted diagonal is at most 2b - 1, Section 10.2
LIMIT = 2_081_000  # the bound for the sum of w, in units of 10^-6


@lru_cache(maxsize=None)
def w(x):
    return 10**6 * (x - A)**12 // (B - A)**12


def D(t, u, v):
    return ONE**3 + 2 * t * u * v - ONE * (t * t + u * u + v * v)


def holds(t, first, second, bound, same):
    """Let K_1 and K_2 have products in the ranges first and second with two points, whose product is in the range t. True if
    K_1 and K_2 have a product > bound (same side) or < bound (opposite sides, None: the product of the two points)
    on the whole box. The corners are enough."""
    lo, hi = t
    for p, q, r, k in product(*first, *second):
        d, e = (min(D(s, x, y) for s in t) for x, y in ((p, q), (r, k)))
        assert d > 0 and e > 0
        if same:
            g = bound * (ONE**2 - lo * lo) - ONE * (p * r + q * k) + hi * (p * k + q * r)
        else:
            g = ONE * (p * r + q * k) - lo * (p * k + q * r) - (lo if bound is None else bound) * (ONE**2 - hi * hi)
        if g >= 0 and d * e <= g * g:
            return False
    return True


@lru_cache(maxsize=100000)
def disordered(t, u, v):
    """The other diagonal of a crossing with a diagonal t and two sides u, v at a corner is always smaller than t."""
    return holds(t, (u, v), (CONTACT, CONTACT), None, False)


def halves(box):
    i = max(range(len(box)), key=lambda i: box[i][1] - box[i][0])
    x, y = box[i]
    z = (x + y) // 2
    assert x < z < y
    return [box[:i] + (part,) + box[i + 1:] for part in ((x, z), (z, y))]


def contact(ux, uy, xy, xv, uz, xz):
    """YV is a contact. Number of boxes."""
    if (sum(w(p[0]) for p in (ux, ux, uy, xy, xv, uz, xz)) > LIMIT  # the retained diagonal YZ is at least UX
            or holds(ux, (uy, xy), (uz, xz), None, False)
            or holds(ux, (uy, xy), ((LOW, A), xv), A, True)):
        return 1
    return sum(contact(*box) for box in halves((ux, uy, xy, xv, uz, xz)))


GRID = (A, 720000000, 735000000, 750000000, 760000000, 770000000, 775000000, 780000000, 785000000, B)


@lru_cache(maxsize=100000)
def other_sides(t, u, v):
    """A lower bound for the sum of w over the two other sides of a crossing with the omitted diagonal t and the sides u, v."""
    if disordered(t, u, v):
        return LIMIT + 1

    def search(x, y):
        if holds(t, (u, v), ((GRID[x], GRID[y]), CONTACT), None, False):
            return LIMIT + 1
        if x + 1 < y:
            z = (x + y) // 2
            return min(search(x, z), search(z, y))
        for i in range(len(GRID) - 1):
            if not holds(t, (u, v), ((GRID[x], GRID[y]), (GRID[i], GRID[i + 1])), None, False):
                return w(GRID[x]) + w(GRID[i])
        return LIMIT + 1
    return search(0, len(GRID) - 1)


def two_crossings(xy, ux, uy, vx, vy):
    """UX and VY are omitted diagonals of quadrilaterals with the common side XY. Number of boxes."""
    if (disordered(ux, uy, xy) or disordered(vy, vx, xy) or holds(xy, (ux, uy), (vx, vy), LOW, False)
            or sum(w(p[0]) for p in (xy, ux, ux, uy, vx, vy, vy)) + other_sides(ux, uy, xy) + other_sides(vy, vx, xy) > LIMIT):
        return 1
    return sum(two_crossings(*box) for box in halves((xy, ux, uy, vx, vy)))


def main():
    print('PASS YV is a contact,', contact(OMITTED, CONTACT, CONTACT, CONTACT, CONTACT, CONTACT), 'boxes', flush=True)
    print('PASS no two crossings with a common side,', two_crossings(CONTACT, OMITTED, CONTACT, CONTACT, OMITTED), 'boxes')


if __name__ == '__main__':
    main()
