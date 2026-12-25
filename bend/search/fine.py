from speed import *
import speed


def job2(keypath):
    key, path = keypath
    j, i, k = key
    dest = wd / "build" / os.getenv("BEND_TARGET", "fine") / f"{j}.{i}.{k}.{path}"
    if dest.exists():
        return True
    d, b, sf = current(key, path)
    if not b:
        dest.write_text('["E"]')
        return True
    y, tau, _, pr, par = loadroot(key, sf)
    X, E = ref(j, i, polar.start(key))
    settings = setupcost(j, i, k, b, X, y, tau, True, [9, 5, 3, 2])
    t0 = time.process_time()
    best = -100
    obs = []
    for st, n in [(3, 450), (4, 740), (4, 1330), (4, 1750), (4, 2590)]:
        y, r, rg = quick(j, b, y, st, n)
        a = cert(j, y, tau, settings)
        val = float(law.score(d, b, a))
        obs.append(round(val, 7))
        if val > best:
            keep = y.copy(), rg.copy()
            best = val
        if val > 0:
            dest.write_text(json.dumps(a, separators=(",", ":")))
            break
        if n > 1000 and val < -0.00045:
            break
    else:
        pass
    if not dest.exists():
        np.savez(str(dest) + ".npz", y=keep[0], G=keep[1], t=tau)
    print(
        j,
        i,
        k,
        path,
        int(dest.exists()),
        round(best, 7),
        obs,
        np.round(y[dg : dg + 6] * 1000, 2).tolist(),
        round(time.process_time() - t0, 2),
        flush=True,
    )
    return dest.exists()


def jobs():
    s = []
    for key in sorted(polar.roots):
        if str(key[0]) not in os.getenv("CASES", "8") or base(key).exists():
            continue
        for z, path in leaves(key):
            if key[0] == 8 and path[-1] == "0":
                continue
            if key[0] == 3 and not path.endswith("1111"):
                continue
            s.append((key, path[: int(os.getenv("LEVEL", 4))]))
    return sorted(set(s))


if __name__ == "__main__":
    os.environ.setdefault("ENGINE", "dense.so")
    startlab()
    (wd / "build" / os.getenv("TARGET", "fine")).mkdir(exist_ok=True)
    js = jobs()
    print("jobs", len(js))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        team.map(job2, js, chunksize=1)
