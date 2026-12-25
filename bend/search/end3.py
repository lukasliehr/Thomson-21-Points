from fine import *


def patch(args):
    k, path, L, M, b, c = args
    key = (3, 77, k)
    j, i, k = key
    rid = wd / "build/hot" / f"3.77.{k}.{path}"
    dest = wd / "build/finish" / f"3.77.{k}.{path}.{L}.{M}.{b}.{c}"
    d, box, sf = current(key, path)
    V = np.load(str(rid) + ".npz")
    y, tau, rg = V["y"], V["t"], V["G"]
    X = V["X"]
    speed.NAMES[0] = (2, L, M)
    speed.NAMES[1] = (3, L, M)
    params = setupcost(j, i, k, box, X, y, tau, False, [15, 8, 3, 2])
    if b:
        y[dg : dg + 2] = np.array([b, c]) * 0.001
    obs = []
    best = -1
    t0 = time.process_time()
    for st, n in [(3, 820), (4, 1370), (4, 2290), (4, 3140), (4, 3350)]:
        y, v, G = quick(j, box, y, st, n)
        a = cert(j, y, tau, params)
        val = law.score(d, box, a)
        obs.append(round(float(val), 7))
        if val > best:
            best = float(val)
            keep = y.copy(), G.copy()
        if val > 0:
            dest.write_text(json.dumps(a, separators=(",", ":")))
            break
        if n > 2100 and obs[-1] < -0.001:
            break
        if n > 2600 and obs[-1] < -0.00065:
            break
    if not dest.exists():
        np.savez(str(dest) + ".npz", y=keep[0], G=keep[1], t=tau, X=X)
    print(
        k,
        path,
        L,
        M,
        b,
        c,
        round(best, 7),
        obs,
        np.round(y[dg : dg + 2] * 1000, 3).tolist(),
        round(time.process_time() - t0, 1),
        flush=True,
    )


if __name__ == "__main__":
    os.environ["ENGINE"] = "dense.so"
    startlab()
    (wd / "build/finish").mkdir(exist_ok=True)
    js = [
        (int(f.name.split(".")[2]), f.name.split(".")[3], *z)
        for z in [(1.7, 0.7, 6.6, 6.4), (1.6, 0.8, 5.2, 4.9), (1.9, 0.65, 6.5, 5.0)]
        for f in (wd / "build/hot").glob("*.npz")
    ]
    print("jobs", len(js))
    with mp.get_context("fork").Pool(13) as team:
        team.map(patch, js, chunksize=1)
