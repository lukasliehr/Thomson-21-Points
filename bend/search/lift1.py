from lens1 import *


def patch(item):
    j, i, path, mode = item
    d, b, x = get(j, i, path)
    dest = folder(j, i) / ("r" + path)
    if dest.exists():
        return True
    sf = np.load(str(dest) + ".npz")
    X, y, tau = sf["X"], sf["y"], sf["t"]
    install(j, i)
    if mode == 1:
        y[dg : dg + 6] = [0.007, 0.005, 0.002, 0.0003, 0.0001, 0.0002]
    if mode == 2:
        y[dg : dg + 6] = [0.002, 0.002, 0.001, 0.00004, 0.00004, 0.00004]
    if mode == 3:
        y[dg : dg + 6] = [0.005, 0.004, 0.002, 0.00004, 0.00004, 0.00004]
        speed.NAMES[0] = (0, 1.3, 1)
        speed.NAMES[1] = (1, 1.3, 1)
    settings = setupcost(
        j,
        i,
        None,
        b,
        X,
        y,
        tau,
        False,
        [[16, 7, 3, 2], [13, 6, 3, 3], [16, 8, 4, 3], [12, 7, 2, 2]][mode],
    )
    t0 = time.process_time()
    best = -1
    obs = []
    for stage, n in [(3, 510), (4, 1600), (4, 2260), (4, 2730), (4, 2990)]:
        y, v, G = quick(j, b, y, stage, n)
        obs.append(round(float(v), 6))
        if v > best:
            best = v
            keep = y.copy(), G.copy()
        if v > 0:
            q = cert(j, y, tau, settings)
            val = law.score(d, b, q)
            obs.append(round(float(val), 7))
            if val > 0:
                tmp = dest.with_suffix(f".{mode}.ok")
                tmp.write_text(json.dumps(q, separators=(",", ":")))
                tmp.replace(dest)
                break
        if n == 1600 and v < -0.0025:
            break
        if n == 2260 and v < -0.0015:
            break
        if n == 2730 and v < -0.0009:
            break
    if not dest.exists():
        np.savez(str(dest) + f".{mode}.npz", y=keep[0], G=keep[1], t=tau, X=X)
    print(
        j,
        i,
        path,
        mode,
        int(dest.exists()),
        round(best, 7),
        obs,
        np.round(y[dg : dg + 6] * 1000, 3).tolist(),
        round(time.process_time() - t0, 1),
        flush=True,
    )
    return dest.exists()


if __name__ == "__main__":
    os.environ["ENGINE"] = "dense.so"
    startlab()
    jobs = []
    for m in os.getenv("MODES", "01"):
        for arg in sys.argv[1:]:
            j, i, n = map(int, arg.split("."))
            s = sorted(set(k[:n] for k in finds(j, i) if len(k) >= n))
            jobs.extend(
                (j, i, k, int(m)) for k in s if (folder(j, i) / ("r" + k + ".npz")).exists()
            )
    print("jobs", len(jobs))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        scores = team.map(patch, jobs, chunksize=1)
    print("pass", sum(scores), "of", len(jobs))
