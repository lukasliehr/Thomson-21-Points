"""Steps 6.1 and 6.2. The 19 cells of cells.json, in exact rational arithmetic.

    python3 cells.py [NAME ...]

Let I be the box of a cell: the box D of envelope.json with the listed intervals and all their images under the listed
permutations. For a ball b of the cell let c_b be the products of its table, after the listed relabelling, and
delta_b(x)^2 = sum (t_ij - c_b,ij)^2. The certificate proves for every configuration with products in I
    E(x) + sum q_ij(t_ij) >= B.
The program checks that q_ij agrees with -sum_b lambda_b (t - c_b,ij)^2 up to a total error e on [-1,1], and that
    U - B + e < sum_b lambda_b r_b^2.
So E(x) <= U implies delta_b(x) < r_b for a ball b, and E(x) > U on the whole cell if it has no ball. The numbers r_b are at
most the radii of ../part5_balls/centers.json. If the cell has a relabelling "via", the certificate is applied to the
relabelled configuration."""
import json
import sys
import time
from math import isqrt

from certificate import Certificate, Q, bound, expand, here, load, pairs

U = Q('167.6416224')
D = json.loads((here / 'envelope.json').read_text())['intervals']
CENTERS = json.loads((here / '../part5_balls/centers.json').read_text())


def move(p, e):
    return tuple(sorted((p[e[0]], p[e[1]])))


def products(name, p):
    """Rational numbers within 1e-20 of the products of the table, where the new label i has the old label p[i]."""
    X = [[int(v) for v in row.split()] for row in (here / f'../part5_balls/{name}.txt').read_text().splitlines()]
    assert len(X) == 21 and sorted(p) == list(range(21))
    out = {}
    for i, j in pairs:
        x, y = X[p[i]], X[p[j]]
        d, m = sum(a * b for a, b in zip(x, y)), sum(a * a for a in x) * sum(b * b for b in y)
        g = 10**21
        root = isqrt(d * d * g * g // m)  # |d|/sqrt(m) in units of 1/g, error below one unit
        out[i, j] = Q(root if d >= 0 else -root, g)
    return out


def verify(c):
    begin = time.time()
    ct, clusters = Certificate(expand(load(c['certificate']))), load(c['clusters'])
    # The box of the cell.
    box = {e: (Q(a, 10**6), Q(b, 10**6)) for e, (a, b) in zip(pairs, D, strict=True)}
    for p in c['permutations']:
        assert sorted(p) == list(range(21))
        for k, (a, b) in c['box'].items():
            e = move(p, tuple(map(int, k.split(','))))
            box[e] = max(box[e][0], Q(a)), min(box[e][1], Q(b))
    if c.get('via'):
        assert sorted(c['via']) == list(range(21))
        box = {e: box[move(c['via'], e)] for e in pairs}
    assert all(ct.pair[e]['lo'] <= box[e][0] and ct.pair[e]['hi'] >= box[e][1] for e in pairs)
    balls = []
    for b in c['balls']:
        r, weight = Q(b['radius']), Q(b['lambda'])
        assert 0 < r <= Q(CENTERS[b['table']]['products']) and 0 < weight < 1
        balls.append((weight, products(b['table'], b.get('relabel', list(range(21)))), r))
    error = Q(1, 10**15)  # rounding of the products: 210 pairs, weights below 1
    for e in pairs:
        have = ct.pair[e]['extra'] + [0] * 3
        assert not any(have[3:])
        want = [-sum(w * g[e]**2 for w, g, _ in balls), 2 * sum(w * g[e] for w, g, _ in balls), -sum(w for w, _, _ in balls)]
        error += sum(abs(a - b) for a, b in zip(have, want))
    B = bound(ct, clusters)['bound']
    margin = sum(w * r * r for w, _, r in balls) - (U - B + error)
    assert margin > 0
    text = 'in one of %d balls about %s' % (len(balls), ' '.join(sorted({b['table'] for b in c['balls']}))) if balls else 'energy above U'
    print(f'PASS {c["name"]}: {text}, B = {float(B):.9f}, margin {float(margin):.2e}, {time.time() - begin:.0f} s', flush=True)


if __name__ == '__main__':
    cells = json.loads((here / 'cells.json').read_text())
    names = [c['name'] for c in cells]
    assert len(set(names)) == len(names) == 19 and set(sys.argv[1:]) <= set(names)
    for c in cells:
        if len(sys.argv) < 2 or c['name'] in sys.argv[1:]:
            verify(c)
