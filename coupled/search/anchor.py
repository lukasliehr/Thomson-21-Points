from focus import *
from models import data, template, pairs, np
from scipy.optimize import minimize


def center(j, i, b):
    d = data[j][0]
    T = template(j)
    matrix = np.eye(21)
    matrix[np.triu_indices(21, 1)] = T
    X = np.linalg.eigh(matrix, UPLO="U")[1][:, -3:]
    G = matrix + np.triu(matrix, 1).T
    X = X @ np.diag(np.sqrt(np.linalg.eigvalsh(G)[-3:]))
    base = X.copy()
    lo, hi = np.array(b).T * 1.0e-6
    edges = np.array(d.edges)
    a, r = np.array(pairs)[edges].T
    u, v = np.array(pairs)[d.opp].T
    weak = hi[edges] <= 0.44000000001
    mark = lo[d.opp] > 0.4399999999
    I, J = np.triu_indices(21, 1)

    def energy(y):
        y = y.reshape(21, 3)
        n = np.linalg.norm(y, axis=1)[:, None]
        x = y / n
        unit = x
        g = x @ x.T
        t = g[I, J]
        h = 1 / np.sqrt(np.maximum(0.001, 2 - 2 * t))
        diff = t - np.clip(t, lo, hi)
        f = h.sum() + pen * diff @ diff
        s = np.zeros((21, 21))
        s[I, J] = h**3 + 2 * pen * diff
        # The two weak faces must satisfy the signed support relation.
        z = t[edges]

        def term(p):
            x, y = g[a, p], g[r, p]
            D = np.maximum(0.02, 1 + 2 * x * y * z - x * x - y * y - z * z)
            return (x + y - 1 - z) / np.sqrt(D), D

        U, Du = term(u)
        V, Dv = term(v)
        w = np.maximum(0, (U + V) * weak)
        f += pen * w @ w
        for p, m, t2 in [(u, U, Du), (v, V, Dv)]:
            x, y = g[a, p], g[r, p]
            for first, second, da in [
                (a, p, 1 / np.sqrt(t2) - (y * z - x) * m / t2),
                (r, p, 1 / np.sqrt(t2) - (x * z - y) * m / t2),
                (a, r, -1 / np.sqrt(t2) - (x * y - z) * m / t2),
            ]:
                np.add.at(s, (first, second), 2 * pen * w * da)
        q = np.maximum(0, (t[d.opp] - z) * mark)
        f += pen * q @ q
        np.add.at(s, (a, r), -2 * pen * q)
        np.add.at(s, (u, v), 2 * pen * q)
        x = unit
        b0 = (s + s.T) @ x
        return float(f), ((b0 - x * np.sum(x * b0, axis=1)[:, None]) / n).ravel()

    for pen in [10.0, 200.0, 2000.0]:
        result = minimize(
            energy, X.ravel(), method="L-BFGS-B", jac=True, options={"maxiter": 270, "ftol": 1e-14}
        )
        X = result.x.reshape(21, 3)
    X /= np.linalg.norm(X, axis=1)[:, None]
    return (X @ X.T)[a, r], result.fun - 167.6416224


def job(args):
    j, i, key, sel = args
    t = time.process_time()
    d, b, y, seq = sub(j, i, key)
    if sel == 0:
        x = template(j)[d.edges]
        e = 0
    else:
        x, e = center(j, i, b)
        if sel == 2:
            x = (x + template(j)[d.edges]) * 0.5
    config(j, x, [16, 9, 3, 7], True)
    y = start(y)
    for it in [(0, 0, 970, 840, 280), (0, 0, 0, 1170, 870)]:
        y, r = warm(j, y, b, it)
        v = pack(j, x, y)
        sc, m = scalar.verify(d, b, v, 8, 2.0e-7)
        print(j, i, key, sel, round(e, 7), r[0], sc, round(time.process_time() - t, 2), flush=True)
        if sc > 0:
            f = here / f"build/tree{j}-{i}" / ("a" + key + "-" + str(sel))
            f.write_text(json.dumps(["Q", 8, 2.0e-7, v], separators=(",", ":")))
            break


if __name__ == "__main__":
    init()
    scalar.init()
    keys = holes(8, 91)
    with mp.get_context("fork").Pool(3) as team:
        team.map(job, [(8, 91, k, s) for k in keys for s in (1, 2)])
