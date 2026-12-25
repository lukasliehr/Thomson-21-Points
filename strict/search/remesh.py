from base import *


def init():
    global mesh, old
    old = loadlib(tree / "coupled/build/spread.so")
    mesh = loadlib(home / "build/mesh.so")
    for lib in [old, mesh]:
        lib.getspread.argtypes = [ct.c_void_p, ct.c_int]
        lib.getspread.restype = None
    mesh.pickaxes.argtypes = [ct.c_void_p, ct.c_int]
    mesh.pickaxes.restype = None
    scalar.init()


def regime(lib, st, N):
    v = np.zeros((57, N, 2))
    lib.getspread(v.ctypes.data, st)
    return v


def grid(r, d, b, s):
    n = [14, 18, 21, 25, 32][s]
    lo, hi = np.array(b)[d.edges].T * 1.0e-6
    v = lo[:, None] + (hi - lo)[:, None] * np.linspace(0, 1, 250)[None, :]
    if r is None:
        return lo[:, None] + (hi - lo)[:, None] * np.linspace(0, 1, n)[None, :]
    P = np.zeros((57, 250))
    for k, (x, y) in enumerate(r.transpose(0, 2, 1)):
        xp = x
        yp = np.minimum(y, 1)
        good = yp < 0.1
        if good.sum():
            a = np.interp(v[k, :], xp[good], yp[good])
            P[k] = 1 / np.sqrt(0.000035 + np.maximum(0, a - a.min()))
    P += 0.18 * P.mean(axis=1)[:, None] + 1.0e-7
    a = np.cumsum(P[:, :-1] + P[:, 1:], axis=1)
    tot = np.linspace(0, 1, n)
    g = np.zeros((57, n))
    for k, vk in enumerate(v):
        g[k] = np.interp(tot, np.r_[0, a[k] / a[k, -1]], vk)
    return g


def refine(j, b, z, r, st, count):
    d = data[j][0]
    A = grid(r, d, b, st)
    mesh.pickaxes(A.ctypes.data, A.shape[1])
    sched = [0] * 5
    sched[st] = count
    y, v = cost(mesh, j, b, z, sched)
    R = regime(mesh, st, A.shape[1])
    return y, v, R


def actual(d, b, y):
    return float(scalar.verify(d, b, pack(d.j, None, y), 8, 5e-7)[0])


def job(key):
    j, i, path = key
    d, b, x = get(j, i, path)
    tt = time.process_time()
    y, r = cost(old, j, b, x, [0, 0, 320, 460, 180])
    G = regime(old, 4, 41)
    z, t = cost(old, j, b, y, [0, 0, 0, 680, 550])
    out = [r, t, actual(d, b, z)]
    for k, c in [(2, 370), (3, 470), (4, 740)]:
        y, r, G = refine(j, b, y, G, k, c)
        out.extend([r, actual(d, b, y)])
    print(
        " ".join(
            map(
                str,
                [j, i, path or "-"]
                + [round(p, 6) for p in out]
                + [round(time.process_time() - tt, 3)],
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    init()
    keys = testset()
    with mp.get_context("fork").Pool(5) as team:
        team.map(job, keys, chunksize=1)
