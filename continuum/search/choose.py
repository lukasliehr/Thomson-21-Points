"""Numerical selection of a connected set of faces for the final 39 products."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from export import *
import random


def run():
    perm = {int(j): p for j, p in json.load(open(here / "final_maps.json")).items()}
    common = set.intersection(*(edges_for(j, p) for j, p in perm.items()))
    f = triangles(common)
    e = [frozenset(combinations(t, 2)) for t in f]
    v = [frozenset(t) for t in f]
    seed = random.Random(384)
    X = np.loadtxt(tree / "local/reference.txt")
    X /= np.linalg.norm(X, axis=1)[:, None]
    G = X @ X.T
    d = np.zeros((210, 21, 3))
    for k, (i, j) in enumerate(pairs):
        d[k, i] = X[j] - G[i, j] * X[i]
        d[k, j] = X[i] - G[i, j] * X[j]
    K = d.reshape(210, 63) @ d.reshape(210, 63).T
    seen = set()
    stats = []
    adj = [[j for j in range(len(f)) if i != j and e[i] & e[j]] for i in range(len(f))]
    best = np.inf
    for _ in range(60000):
        r = seed.randrange(len(f))
        used = {r: 0}
        covered = v[r]
        put = list(adj[r])
        while put and len(used) < 19:
            if seed.random() < 0.78:
                i = put.pop(0)
            else:
                i = put.pop(seed.randrange(len(put)))
            if v[i] <= covered:
                continue
            used[i] = 1 + min(used[j] for j in adj[i] if j in used)
            covered = covered | v[i]
            add = [j for j in adj[i] if not v[j] <= covered]
            seed.shuffle(add)
            put.extend(add)
        if len(used) != 19:
            continue
        support = frozenset(used)
        if support in seen:
            continue
        seen.add(support)
        edges = sorted(frozenset.union(*(e[i] for i in used)))
        indices = [slot(*t) for t in edges]
        H = np.linalg.inv(K[np.ix_(indices, indices)])
        val = np.sqrt(np.abs(H).sum())
        if val < best:
            best = val
            print(
                "upper coefficient",
                val,
                "max layer",
                max(used.values()),
                "trace",
                np.trace(H),
                flush=True,
            )
            data = [list(f[i]) for i in used]
            (here / "net.json").write_text(json.dumps(data) + "\n")
    print(len(seen))


if __name__ == "__main__":
    run()
