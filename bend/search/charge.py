from warm import *
import trial


def argpack(j, i, b, X, t, amount, l=1, m=1):
    p = st.ta.rec[j, i]["to_record"]
    dirs = [(x, z, q * 0.001 * amount) for x, z, q in direction(t)]
    pr = costmatrix(j, i, b, X, dirs, l, m)
    M = X @ X.T
    pars = []
    for a, c, r in dirs:
        x = p[a]
        y = p[c]
        h = abs(r)
        w = slot(x, y)
        q = M[x, y]
        costs = []
        for k in range(21):
            if k in [x, y]:
                continue
            u, v = slot(y, k), slot(x, k)
            U, V = M[y, k], M[x, k]
            G = (2 - 2 * V) ** (-1.5)
            dy = 3 * G / (2 - 2 * V)
            dx = 3 / (2 - 2 * U) ** 2.5
            la = l / max(0.06, dy) ** 0.75 / max(0.06, dx) ** 0.25
            mu = m / max(0.08, abs(dy * V + G))
            costs.append([round(la * 2**24), round(mu * 2**24)])
        pars.append([x, y, round(r * 2**34), costs])
    return pr, [np.rint(M[I, J] * 2**34).astype("i8").tolist(), pars]


def main(arg):
    j, i, path = arg
    pref = wd / "build" / os.getenv("NAME", "charge") / f"{j}.{i}.{path}"
    if pref.exists():
        return
    t0 = time.process_time()
    d, b, _ = get(j, i, path)
    state = np.load(str(name(j, i, path)) + ".state.npz")
    y, tau, rg = state["y"], state["t"], state["G"]
    X, E = ref(j, i, b)
    t = int(os.getenv("DIR", 7))
    amt = float(os.getenv("AMT", 0.0024)) * 1000
    pr, params = argpack(j, i, b, X, t, amt)
    trial.lib.price(pr.ctypes.data)
    models.config(j, tau, [9, 5, 3, 2], True)
    obs = []
    best = -1
    for st, n in [(3, 420), (4, 645), (4, 1070), (4, 1420), (4, 1930)]:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        obs.append(round(v, 7))
        if v > best:
            best = v
            keep = y.copy(), rg.copy()
        if v > 0.00035 or (n > 1050 and v > 0.00009):
            break
    Y, G = keep
    w = lifted(j, Y, tau)
    pref.write_text(json.dumps(["T", 9, 2.0e-7, w, params], separators=(",", ":")))
    np.savez(str(pref) + ".npz", y=Y, G=G, t=tau, pr=pr)
    print(
        j, i, path, round(best, 7), round(E, 7), obs, round(time.process_time() - t0, 2), flush=True
    )


if __name__ == "__main__":
    config()
    (wd / "build" / os.getenv("NAME", "charge")).mkdir(exist_ok=True)
    jobs = [(8, i, k) for i in [71, 72] for k in need(8, i)]
    print("jobs", len(jobs))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 16))) as team:
        team.map(main, jobs, chunksize=1)
