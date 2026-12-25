"""Step 1.4. Crossings and five points in contact, by the positivity of small integer matrices.
AnalyticArguments/part1_minimizers.md, Section 5. Products are integers divided by Q."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError('Assertions required')
Q, A, B, T, S = 10000, 4400, 7915, 7860, 7790  # 1, .44, .7915, .786, .779


def positive(matrix):
    """Elimination without fractions (Bareiss) and Sylvester's criterion."""
    d = 1
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        matrix = [[(pivot * a - row[0] * b) // d for a, b in zip(row[1:], matrix[0][1:])] for row in matrix[1:]]
        d = pivot
    return True


def main():
    assert 0 < A < S < T <= B < Q
    assert (Q + 2 * A) * Q > 3 * B * B  # no point lies in a triangle of contacts
    # Angles between edges of R are above beta/2, Section 7.
    for u, v in product((A, B), repeat=2):
        assert (B * Q - u * v)**2 * (2 * Q + 2 * A) < (Q * Q - u * u) * (Q * Q - v * v) * (Q + 2 * A)
    for u, v, w in ((T, T, T), (B, B, S), (S, S, B)):  # a crossing without the side 01
        assert positive([[Q, -A, A, -u], [-A, Q, -v, A], [A, -v, Q, -w], [-u, A, -w, Q]])
    pairs = list(combinations(range(5), 2))
    count = 0
    for size in range(3):  # pairs above T form a matching of this size
        matching = [(2 * i, 2 * i + 1) for i in range(size)]
        ranges = [(T, B) if e in matching else (A, S if e[0] < 2 * size else T) for e in pairs]
        for corner in product(*ranges):
            g = [[Q * (i == j) for j in range(5)] for i in range(5)]
            for (i, j), x in zip(pairs, corner):
                g[i][j] = g[j][i] = x
            assert positive([[g[i][u] * (j == v) - g[i][v] * (j == u) + g[j][v] * (i == u) - g[j][u] * (i == v)
                              for u, v in pairs] for i, j in pairs])
            count += 1
    print('PASS crossings complete a 4-clique, no five points in contact,', count, 'matrices of order 10')


if __name__ == '__main__':
    main()
