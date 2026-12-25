from fine import *
from bend.search import screen


def rebuild(arg):
    key, path = arg
    j, i, k = key
    d, b, sf = current(key, path)
    dest = wd / "build" / os.getenv("LEVELNAME", "hot") / f"{j}.{i}.{k}.{path}"
    if dest.exists():
        return True
    if not b:
        dest.write_text('["E"]')
        return True
    t0 = time.process_time()
    z = sol[k][:1391] / 2**34
    X = ref(j, i, b)
    # Use the price only on the active shape for this subdomain.
    X, E = X
    tau = (X @ X.T)[I, J][d.edges]
    z, q = cost(highfit.old, j, b, z, [0, 0, 420, 660, 430])
    y = seed(z, X, 0.075)
    y, r = cost(highfit.hsp, j, b, y, [0, 0, 0, 640, 520])
    y = np.r_[y, models.start(z)[1391:]]
    s = setupcost(j, i, k, b, X, y, tau, True, [13, 6, 3, 2])
    if E > 0.003 or "0" in path[2:]:
        y[dg : dg + 6] *= 0.3
    obs = [round(float(q), 6), round(float(r), 6)]
    best = -1
    for st, n in [(2, 490), (3, 780), (4, 1370), (4, 2170), (4, 2440)]:
        y, v, G = quick(j, b, y, st, n)
        obs.append(round(float(v), 6))
        if v > best:
            best = v
            keep = y.copy(), G.copy()
        if v > 0.00004:
            a = cert(j, y, tau, s)
            val = float(law.score(d, b, a))
            obs.append(round(val, 7))
            if val > 0:
                dest.write_text(json.dumps(a, separators=(",", ":")))
                break
        if n >= 1370 and best < -0.0015:
            break
        if n >= 2170 and best < -0.0006:
            break
    if not dest.exists():
        np.savez(str(dest) + ".npz", y=keep[0], G=keep[1], t=tau, X=X)
    print(
        k,
        path,
        int(dest.exists()),
        round(E, 5),
        obs,
        round(time.process_time() - t0, 1),
        flush=True,
    )
    return dest.exists()


def has(key, path):
    for group in ["hot", "screen"]:
        for n in range(len(path) + 1):
            if (wd / "build" / group / f"3.77.{key[2]}.{path[:n]}").exists():
                return True
    return False


if __name__ == "__main__":
    os.environ.setdefault("ENGINE", "dense.so")
    startlab()
    sol = np.array(json.loads(lzma.decompress((repo / "crown59/six.xz").read_bytes())), dtype="d")
    (wd / "build" / os.getenv("LEVELNAME", "hot")).mkdir(exist_ok=True)
    js = [(k, p) for k, p in screen.targets(int(sys.argv[1])) if not has(k, p)]
    print("jobs", len(js))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        team.map(rebuild, js, chunksize=1)
