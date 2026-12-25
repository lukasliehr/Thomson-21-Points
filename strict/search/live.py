from base import *

sys.path.insert(0, str(tree / "flux/search"))
from collections import Counter
import solve

solve.place = tree / "flux/build/return"


def short(j, i, n):
    return sorted(set(k[:n] for k in solve.missing(j, i)))


def leaves(j, i, n):
    return [(j, i, k) for k in short(j, i, n)]


if __name__ == "__main__":
    for j, i in [(3, 155), (8, 71), (8, 72), (8, 70)]:
        q = solve.missing(j, i)
        print(j, i, len(q), Counter(map(len, q)))
        print("costs by depth", [(n, len(short(j, i, n))) for n in range(10, 36, 3)])
