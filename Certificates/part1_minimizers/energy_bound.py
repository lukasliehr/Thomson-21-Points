"""Step 1.1. The energy of the trial configuration is below U = 167.6416224, with integers."""
from itertools import combinations
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def main():
    path = Path(__file__).resolve().parent / '../minimizer/reference.txt'
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    assert len(rows) == 21 and all(len(r) == 3 and dot(r, r) > 0 for r in rows)
    k = 10**36
    energy = 0
    for x, y in combinations(rows, 2):
        a, b = dot(x, y), isqrt(dot(x, x) * dot(y, y))
        if a < 0:
            b += 1
        assert b > a  # a/b is at least the product of the normalized rows
        energy += isqrt(k * k * b // (2 * b - 2 * a)) + 1
    assert 10**7 * energy < 1676416224 * k
    print(f'PASS energy of the trial configuration below {energy // 10**20}/10^16 < 167.6416224')


if __name__ == '__main__':
    main()
