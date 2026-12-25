from lens import *
from phys import center as ref
from scipy.special import eval_legendre


def seed(y, X, width=0.01):
    g = np.random.default_rng(42)
    a = np.zeros((sum(ranks), 21))
    a[ids] = y[:525].reshape(-1, 21)
    for k, (b, e) in enumerate(zip(offsets, offsets[1:]), start=1):
        m = [9, 3, 4, 3, 2, 4, 0, 0, 0, 0, 0][k - 1]
        Z = eval_legendre(k, X @ X.T)
        w, v = np.linalg.eigh(Z + 10 * a[b : b + m].T @ a[b : b + m])
        n = e - b - m
        a[b + m : e] = v[:, :n].T * width * np.minimum(1, 0.01 / (0.0001 + np.abs(w[:n])))[:, None]
    return np.r_[a.ravel(), y[525:]]


def run(item):
    j, i, path, wd = item
    d, b, x = get(j, i, path)
    t0 = time.process_time()
    z, a = cost(highfit.old, j, b, x, [0, 0, 150, 240, 40])
    out = []
    X = ref(j, i, b)[0]
    t = (X @ X.T)[np.triu_indices(21, 1)][d.edges]
    v = seed(z, X, wd)
    v, r = cost(highfit.hsp, j, b, v, [0, 0, 0, 620, 470])
    G = remesh.regime(highfit.hsp, 4, 41)
    models.config(j, t, [18, 8, 2, 4], True)
    y = np.r_[v, models.start(z)[1391:]]
    for k, (st, c) in enumerate([(2, 410), (3, 620), (4, 1100), (4, 1430)]):
        y, r, G = remesh.refine(j, b, y, G, st, c)
        out.append(r)
    w = lifted(j, y, t)
    s, report = high.score(d, b, w, 9, 3e-7)
    out.append(s)
    print(
        " ".join(
            map(
                str,
                [j, i, path, wd]
                + [round(p, 7) for p in out]
                + [round(time.process_time() - t0, 3)],
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    js = [
        (j, i, "1" * l, w)
        for w in [0.03, 0.08, 0.008]
        for j, i, l in [(3, 155, 28), (3, 155, 33), (8, 70, 18), (8, 71, 12)]
    ]
    with mp.get_context("fork").Pool(4) as team:
        team.map(run, js, chunksize=1)
