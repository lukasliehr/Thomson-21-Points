from pathlib import Path
import sys, json
import itertools as it
import numpy as np

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
from core import states as st
from core.states import slot, pairs, ta
from gate.screen import tables

C = ta.C
P = ta.groups
F = {tuple(sorted(f)) for f in ta.chart["faces"] if set(it.combinations(sorted(f), 2)) <= C}


def conn(Q):
    rem = set(range(21)) - set(Q)
    H = {f for f in F if not set(f) - rem}
    while H:
        f = H.pop()
        seen = set(f)
        E = {e for e in it.combinations(f, 2)}
        changed = True
        while changed:
            changed = False
            for g in list(H):
                if not set(it.combinations(g, 2)) & E:
                    continue
                H.remove(g)
                E.update(it.combinations(g, 2))
                seen.update(g)
                changed = True
        if seen == rem:
            return True
    return False


def edges():
    for q in it.combinations(range(21), 4):
        if q != min(tuple(sorted(p[v] for v in q)) for p in P):
            continue
        connected = conn(q)
        A = [
            [
                u
                for u in range(21)
                if u not in q
                and tuple(sorted((u, v))) in C
                and not any(tuple(sorted((u, w))) in C for w in set(q) - {v})
            ]
            for v in q
        ]
        for a in it.product(*A):
            yield connected, a, q


def arr(z):
    x = np.zeros((21, 21))
    x[np.triu_indices(21, 1)] = z
    return x + x.T


def calc():
    m = list(edges())
    print(len(m), sum(k for k, a, q in m))
    A = np.array([a for k, a, q in m])
    Q = np.array([q for k, a, q in m])
    Z = arr(np.array(tables()[0]) / 1e12)
    l, u = map(arr, np.array(json.loads((root / "flux/live.json").read_text())["envelope"]).T / 1e6)
    for H in [u, np.minimum(0.44, u), np.minimum(u, Z + 0.23), Z]:
        h = H[A[:, :, None], Q[:, None, :]]
        h[:, range(4), range(4)] = -1
        K = (3 + h) / 2 / (2 - 2 * h) ** 1.5
        K[:, range(4), range(4)] = 0
        z = Z[A, Q]
        score = (2 - 2 * z[:, :, None]) ** 1.5 * K
        x = np.ones(z.shape)
        for k in range(12):
            x = (score @ x[:, :, None])[:, :, 0]
        v = x.mean(1) ** (1 / 12)
        for t in (False, True):
            ids = [j for j in v.argsort() if not t or m[j][0]][:2]
            for j in ids:
                print("t", t, m[j], round(v[j], 6), z[j].round(3).tolist(), h[j].round(3).tolist())


if __name__ == "__main__":
    calc()
