"""Reconstruct the improved 59-contact domains and preserve the polar sum at splits."""

if __package__:
    pass
else:
    pass
from core.states import ta, slot
from strict import focus

roots = {
    (j, i, k): focus.original(j, i, b)
    for j, i, k, b in focus.labels()
    if (j, i) in [(3, 77), (8, 23)]
}


def polar(j, i):
    p = ta.rec[j, i]["to_record"]
    return [slot(p[0], p[k]) for k in (2, 15)]


def project(key, b):
    if b is None:
        return
    j, i, k = key
    d = ta.data[j][0]
    x, y = polar(j, i)
    for _ in range(3):
        for u, v in [(x, y), (y, x)]:
            b[u][0] = max(b[u][0], 950000 - b[v][1])
            b[u][1] = min(b[u][1], 1120000 - b[v][0])
        if key == (3, 77, 2):
            b[x][1] = min(b[x][1], b[y][1])
            b[y][0] = max(b[y][0], b[x][0], 475000)
        if b[x][0] >= b[x][1] or b[y][0] >= b[y][1] or not d.refine(b):
            return
    return b


def start(key):
    # Already accepted roots use the unmodified domains used by hub.py.
    b = [r.copy() for r in roots[key]]
    assert ta.data[key[0]][0].refine(b)
    return b


def child(key, b, u, q, c):
    return project(key, ta.data[key[0]][0].child(b, u, 1 - int(c), q))
