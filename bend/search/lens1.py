from lone import *
from strict.search.repair import options


def folder(j, i):
    return wd / "build" / os.getenv("SINGLE", "lenses") / f"{j}.{i}"


def finds(j, i, key=""):
    if (folder(j, i) / ("r" + key)).exists():
        return
    f = repo / "flux/build/return" / f"{j}.{i}" / ("r" + key)
    if not f.exists():
        yield key
    elif f.read_text().startswith('["B"'):
        for c in "01":
            yield from finds(j, i, key + c)


def trialjob(arg):
    j, i, path = arg
    dest = folder(j, i) / ("r" + path)
    if dest.exists():
        return True
    d, b, x = get(j, i, path)
    if not b:
        dest.write_text('["E"]')
        return True
    t0 = time.process_time()
    z, a = cost(highfit.old, j, b, x, [0, 0, 290, 450, 180])
    if a > 0.0001:
        w = pack(j, None, z)
        q = scalar.verify(d, b, w, 8, 7e-7)[0]
        if q > 0:
            dest.write_text(json.dumps(["Q", 8, 7e-7, w], separators=(",", ":")))
            return True
    X, E = ref(j, i, b)
    tau = (X @ X.T)[I, J][d.edges]
    y = seed(z, X, 0.075)
    y, v = cost(highfit.hsp, j, b, y, [0, 0, 0, 840, 560])
    y = np.r_[y, models.start(z)[1391:]]
    install(j, i)
    settings = setupcost(j, i, None, b, X, y, tau, True)
    y[dg : dg + 6] = [0.0047, 0.003, 0.0015, 0.0002, 0.0002, 0.0002]
    if E > 0.009:
        y[dg : dg + 6] *= 0.3
    obs = [round(float(a), 6), round(float(v), 6)]
    best = -1
    for st, n in [(2, 470), (3, 710), (4, 1270), (4, 2060)]:
        y, v, G = quick(j, b, y, st, n)
        obs.append(round(float(v), 6))
        if v > best:
            best = v
            keep = y.copy(), G.copy()
        if v > 0.00008:
            q = cert(j, y, tau, settings)
            val = law.score(d, b, q)
            obs.append(round(float(val), 7))
            if val > 0:
                dest.write_text(json.dumps(q, separators=(",", ":")))
                break
        if n == 710 and v < -0.003:
            break
        if n == 1270 and v < -0.0011:
            break
    if not dest.exists():
        np.savez(str(dest) + ".npz", y=keep[0], G=keep[1], t=tau, X=X)
    print(
        j,
        i,
        path,
        int(dest.exists()),
        round(E, 6),
        round(best, 6),
        obs,
        round(time.process_time() - t0, 1),
        flush=True,
    )
    return dest.exists()


def schedule():
    js = []
    for arg in sys.argv[1:]:
        j, i, n = map(int, arg.split("."))
        folder(j, i).mkdir(exist_ok=True, parents=True)
        s = sorted(set(k[:n] for k in finds(j, i) if len(k) >= n))
        if "COUNT" in os.environ and s:
            s = [
                s[k]
                for k in np.unique(np.linspace(0, len(s) - 1, int(os.environ["COUNT"])).astype(int))
            ]
        js.extend((j, i, k) for k in s)
    return js


if __name__ == "__main__":
    startlab()
    jobs = schedule()
    print("jobs", len(jobs))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        scores = team.map(trialjob, jobs, chunksize=1)
    print("pass", sum(scores), "of", len(jobs))
