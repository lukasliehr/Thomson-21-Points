from trial import *


def direction(t):
    A = [(16, 17, 1), (17, 16, 1)]
    B = [(16, 13, -1), (17, 6, -1)]
    C = [(11, 3, -1), (7, 10, -1), (19, 9, -1), (20, 8, -1)]
    D = [(11, 17, 1), (7, 16, 1), (19, 17, 1), (20, 16, 1)]
    E = [(16, 7, 1), (16, 20, 1), (17, 11, 1), (17, 19, 1)]
    return [[], A, B, C, D, A + C, A + D, B + C, B + D, C + D, D + E, A + B + C + D][t]


def go(arg):
    j, i, k, t, amt, l, m = arg
    path = need(j, i)[k]
    d, b, _ = get(j, i, path)
    state = np.load(str(name(j, i, path)) + ".state.npz")
    y, tau, rg = state["y"], state["t"], state["G"]
    X, E = ref(j, i, b)
    dirs = [(x, z, q * 0.001 * amt) for x, z, q in direction(t)]
    pr = costmatrix(j, i, b, X, dirs, l, m)
    t0 = time.process_time()
    models.config(j, tau, [9, 5, 3, 2], True)
    obs = []
    for st, n in [(3, 520), (4, 740), (4, 1450), (4, 1650)]:
        lib.price(pr.ctypes.data)
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        obs.append(round(v, 7))
        print("at", t, amt, l, m, n, round(v, 7), round(time.process_time() - t0, 2), flush=True)
    np.savez(wd / "build" / ("warm" + ".".join(map(str, arg))), y=y, t=tau, G=rg)
    print("END", *arg, round(E, 6), *obs, round(time.process_time() - t0, 2), flush=True)


if __name__ == "__main__":
    import trial

    config()
    lib = trial.lib
    js = [
        (8, 71, -1, t, amt, l, m)
        for t, amt in [(6, 2), (7, 2), (8, 2), (10, 2), (11, 1.3)]
        for l, m in [(1, 1), (1, 3), (0.45, 1.8)]
    ]
    with mp.get_context("fork").Pool(15) as team:
        team.map(go, js, chunksize=1)
