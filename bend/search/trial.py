from lab import *
import lens


def costmatrix(j, i, b, X, dirs, scale=1, axis=1):
    p = st.ta.rec[j, i]["to_record"]
    M = X @ X.T
    z = np.zeros((210, 9))

    def sq(v, c, fac):
        v[0] -= fac * c * c
        v[1] += 2 * fac * c
        v[2] -= fac

    for a, c, r in dirs:
        x = p[a]
        y = p[c]
        h = abs(r)
        w = slot(x, y)
        q = M[x, y]
        z[w, 3] += r
        z[w, 8] -= r
        # g(t)*(1-t²)=(1+t)/2 f(t). Use g(t)*t² as an extra column.
        for k in range(21):
            if k in [x, y]:
                continue
            u, v = slot(y, k), slot(x, k)
            U, V = M[y, k], M[x, k]
            G = (2 - 2 * V) ** (-1.5)
            dy = 3 * G / (2 - 2 * V)
            dx = 3 / (2 - 2 * U) ** 2.5
            l = scale / max(0.06, dy) ** 0.75 / max(0.06, dx) ** 0.25
            m = axis / max(0.08, abs(dy * V + G))
            z[v, 3] += r * U
            z[v, 4] -= r * q
            z[u, 1] += r * G
            z[u, 0] -= r * G * U
            z[w, 1] -= r * V * G
            z[w, 0] += r * V * G * q
            sq(z[u], U, 0.5 * h / l)
            sq(z[w], q, 0.5 * h / m)
            z[v, 0] -= 0.5 * h * G * G * (l + m * V * V)
            z[v, 3] += h * G * l
            z[v, 4] += h * m * V * G
            z[v, 5] -= 0.5 * h * l
            z[v, 7] -= 0.5 * h * m
    return z


def config():
    global lib
    setup()
    lib = loadlib(wd / "build/tangent.so")
    models.lib = lib
    remesh.mesh = lib
    for v in ["getspread", "pickaxes", "lift_setup", "metric_beta"]:
        f = getattr(lib, v)
        q = getattr(lens.fitx, v)
        f.argtypes = q.argtypes
        f.restype = q.restype
    lib.price.argtypes = [ct.c_void_p]
    lib.price.restype = None


def trialjob(arg):
    j, i, k, turn, amt, h, l = arg
    path = need(j, i)[k]
    d, b, _ = get(j, i, path)
    state = np.load(str(name(j, i, path)) + ".state.npz")
    y, tau, rg = state["y"], state["t"], state["G"]
    X, E = ref(j, i, b)
    A = [(16, 17, 1), (17, 16, 1)]
    B = [(16, 13, -1), (17, 6, -1)]
    C = [(11, 3, -1), (7, 10, -1), (19, 9, -1), (20, 8, -1)]
    D = [(11, 17, 1), (7, 16, 1), (19, 17, 1), (20, 16, 1)]
    dirs = [(a, b1, c * amt) for a, b1, c in [[], A, B, C, D, A + C, A + D][turn]]
    pr = costmatrix(j, i, b, X, dirs, h, l)
    lib.price(pr.ctypes.data)
    t0 = time.process_time()
    models.config(j, tau, [9, 5, 3, 2], True)
    obs = []
    for st, n in [(3, 285), (4, 565), (4, 970)]:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        obs.append(round(v, 7))
    print(*arg, round(E, 6), *obs, round(time.process_time() - t0, 2), flush=True)


if __name__ == "__main__":
    config()
    jobs = [
        (8, 71, -1, t, amt, 1, 1)
        for t in range(7)
        for amt in ([0] if not t else [0.001, 0.005, 0.015])
    ]
    with mp.get_context("fork").Pool(12) as team:
        team.map(trialjob, jobs, chunksize=1)
