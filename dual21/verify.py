"""Replay binary product partitions after continuum/verify.py."""
import hashlib
import json
import lzma
import multiprocessing as mp
import os
import sys
import time

import numpy as np

if __package__:
    from .tree import Domain, base, canonical, common, digest, first, kernel, start_box, token
else:
    from tree import Domain, base, canonical, common, digest, first, kernel, start_box, token


def replay(job):
    j, b, s, branch = job
    start = time.process_time()
    d = Domain(j)
    numerators = []
    empty = fine = 0

    def visit(c, w):
        nonlocal empty, fine
        assert type(w) == list
        if c is None:
            assert not w
            empty += 1
        elif len(w) in (2, 3):
            cap, x = w[:2]
            high = len(w) == 3
            assert not high or w[2] == 156
            assert type(cap) == int and 0 <= cap <= 4000
            assert len(x) == 1391 and all(type(z) == int and abs(z) <= 2**24 for z in x)
            score = d.score(c, np.array(x, '<i4'), cap, high=high)
            assert score > 0, (j, s, score)
            numerators.append(score)
            fine += high
        else:
            assert len(w) == 4
            t, v, left, right = w
            assert type(t) == int and type(v) == int and 0 <= t < 210
            assert c[t][0] < v < c[t][1]
            visit(d.child(c, t, 1, v), left)
            visit(d.child(c, t, 0, v), right)

    visit(start_box(d, b, s), branch)
    return (len(numerators), min(numerators, default=2**63 - 1),
            empty, fine, time.process_time() - start)


def has_fine(w):
    if len(w) == 4:
        return any(has_fine(t) for t in w[2:])
    return len(w) == 3


def verify(j, boxes, folder=base):
    start = time.monotonic()
    d = Domain(j)
    b = boxes[str(j)] if str(j) in boxes else boxes[j]
    assert len(b) == 210 and all(l <= a < h <= u for (a, h), (l, u) in zip(b, d.root))
    raw = (folder / f'case{j}.xz').read_bytes()
    obj = json.loads(lzma.decompress(raw))
    assert set(obj) == {'record', 'digest', 'trees', 'case'}
    assert obj['case'] == j and obj['record'].encode() + b'\n' == d.row
    assert obj['digest'] == digest(b)
    cases = canonical(d, b)
    assert sorted(obj['trees']) == sorted(map(token, cases))
    if any(has_fine(w) for w in obj['trees'].values()) and not hasattr(kernel, 'fine'):
        kernel.init_fine()
    jobs = [(j, b, s, obj['trees'][token(s)]) for s in cases]
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS', 4))) as team:
        report = team.map(replay, sorted(jobs, key=lambda p: -len(str(p[-1]))), chunksize=1)
    print('PASS case', j, 'closed, SHA256', hashlib.sha256(raw).hexdigest())
    print('initial words', 2**len(first[j]), 'representatives', len(cases),
          'integer comparisons', sum(r[0] for r in report),
          'fine', sum(r[3] for r in report), 'empty children', sum(r[2] for r in report),
          'minimum numerator', min(r[1] for r in report))
    print('CPU %.2f wall %.2f seconds' % (sum(r[4] for r in report), time.monotonic() - start),
          flush=True)


if __name__ == '__main__':
    kernel.init()
    boxes = json.loads((common / 'open.json').read_text())
    for j in (list(map(int, sys.argv[1:])) or sorted(first)):
        verify(j, boxes)
