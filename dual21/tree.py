"""Initial binary subdivisions on six selected products in a triangulation."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

import numpy as np

base = Path(__file__).resolve().parent
common = base.parent / 'continuum'
sys.path.insert(0, str(common))
import kernel
from domain import Domain

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and little endian required')

first = {
    4: (74, 105, 137, 160, 182, 198),
    12: (3, 5, 82, 149, 171, 189),
    20: (2, 5, 62, 105, 127, 150),
    21: (20, 46, 82, 125, 194, 196),
}
CUT = 500000


def load_box(j, prefix=None):
    if prefix is None:
        prefix = common / 'open.json'
    b = json.loads(Path(prefix).read_text())[str(j)]
    d = Domain(j)
    assert len(b) == 210 and all(l <= a < h <= u for (a, h), (l, u) in zip(b, d.root))
    return d, b


def canonical(d, b):
    # The images must preserve both the prefix intervals and the six tests.
    keys = first[d.j]
    assert len(set(keys)) == len(keys) == 6
    assert all(t in d.edges and b[t][0] < CUT < b[t][1] for t in keys)
    maps = [p for p in d.perms if sorted(p[t] for t in keys) == list(keys)
            and all(b[p[t]] == b[t] for t in range(210))]
    assert maps
    words = [s for k in range(7) for s in itertools.combinations(keys, k)]
    seeds = []
    covered = set()
    for s in words:
        if s in covered:
            continue
        seeds.append(s)
        covered.update(tuple(sorted(p[t] for t in s)) for p in maps)
    assert covered == set(words) and len(covered) == 64
    return seeds


def start_box(d, b, s):
    c = [r.copy() for r in b]
    for t in first[d.j]:
        # In a half-open interval the upper endpoint excludes the cut.
        c[t][1 if t in s else 0] = CUT
    return c if d.refine(c) else None


def token(s):
    return ','.join(map(str, s)) or '-'


def digest(b):
    return hashlib.sha256(np.array(b, '<i4').tobytes()).hexdigest()
