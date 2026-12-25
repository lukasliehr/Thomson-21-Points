from models import *
import scalar


def pack(j, tau, y, delta=0.000002):
    out = y[:1391].copy()
    out[945:991] = 0
    out[991] = 1
    d = data[j][0]
    for e in range(57):
        if d.opp.count(d.opp[e]) != 1:
            out[1163 + e] = 0
    if len(y) == 1391:
        return np.rint(out * scalar.scale).astype("i8").tolist()
    b = beta(j, y) - delta
    vals = []
    for f, u in zip(F["cases"][j]["faces"], y[1391:].reshape(38, 24)):
        x = np.array([tau[d.edges.index(slot(f[(i + 1) % 3], f[(i + 2) % 3]))] for i in range(3)])
        ang = np.zeros(3)
        g = u[15:].reshape(3, 3).copy()
        h = np.sqrt(1 + 2 * x.prod() - x @ x)
        for i in range(3):
            ang[i] = np.arctan2(h, x[i] - x[i - 1] * x[i - 2])
            g[i, i] -= 1 / h
            for k in range(3):
                if i != k:
                    g[i, k] += (x[3 - i - k] - x[i] * x[k]) / ((1 - x[k] ** 2) * h)
        L = u[:9].reshape(3, 3)
        w = L @ L.T + np.eye(3) * 0.0001
        H = np.zeros((3, 3))
        for (i, k), a in zip([(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)], u[9:15]):
            H[i, k] = H[k, i] = a
        H -= np.eye(3) * (0.5 * b)
        T = np.block([[0.5 * H + g.T @ w @ g, -g.T @ w], [-w @ g, w]])
        vals.extend(np.r_[ang, x, T[np.triu_indices(6)]])
    return np.rint(np.r_[out, vals] * scalar.scale).astype("i8").tolist()


def probe(item):
    j, i = item
    d, b, y = problem(j, i)
    tau = template(j)[d.edges]
    config(j, tau, [16, 9, 3, 7], True)
    m = np.load(f"build/t{j}-{i}-0.npy")
    for u in [y, m]:
        st = time.process_time()
        v = pack(j, tau, u)
        for dep in [6, 8]:
            s, r = scalar.verify(d, b, v, dep, 1.0e-6)
            print(
                j,
                i,
                len(v),
                dep,
                round(s, 7),
                r[-2:],
                round(time.process_time() - st, 3),
                flush=True,
            )


if __name__ == "__main__":
    init()
    scalar.init()
    with mp.get_context("fork").Pool(3) as team:
        team.map(probe, [(8, 0), (7, 0), (3, 0), (3, 180), (3, 187), (7, 60)])
