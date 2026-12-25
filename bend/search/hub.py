from refine import *
import refine


def initial_run(key):
    j, i, k = key
    dest = wd / "build" / os.getenv("NAME", "hub") / f"{j}.{i}.{k}"
    if dest.exists() or Path(str(dest) + ".npz").exists():
        return
    t0 = time.process_time()
    b, X, E, y, tau, rg = getrow(j, i, k)
    d = data[j][0]
    t = int(os.getenv("DIR", 7))
    amt, l, m = [float(v) for v in os.getenv("RATIOS", "4.7,1.7,.7").split(",")]
    pr, params = argpack(j, i, b, X, t, amt, l, m)
    trial.lib.price(pr.ctypes.data)
    models.config(j, tau, [16, 8, 3, 3], True)
    obs = []
    best = -1
    for st, n in [(2, 570), (3, 920), (4, 1370), (4, 1890), (4, 2120), (4, 2350)]:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        obs.append(round(float(v), 7))
        if v > best:
            best = v
            keep = y.copy(), rg.copy()
        if v > 0.00008:
            u = node(j, params, y, tau)
            val = float(law.score(d, b, u))
            obs.append(round(val, 7))
            if val > 0:
                dest.write_text(json.dumps(u, separators=(",", ":")))
                break
        if n >= 1890 and best < -0.0025:
            break
        if n >= 2120 and best < -0.0015:
            break
    Y, G = keep
    if not dest.exists():
        np.savez(str(dest) + ".npz", y=Y, G=G, t=tau, pr=pr)
        dest.with_suffix(dest.suffix + ".par").write_text(json.dumps(params, separators=(",", ":")))
    print(
        *key,
        int(dest.exists()),
        round(float(best), 7),
        round(E, 6),
        obs,
        round(time.process_time() - t0, 1),
        flush=True,
    )


if __name__ == "__main__":
    os.environ.setdefault("NAME", "hub")
    prep()
    js = [k for k in refine.sub if k[:2] in [(8, 23), (3, 77)]]
    print("jobs", len(js))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 16))) as team:
        team.map(initial_run, js, chunksize=1)
