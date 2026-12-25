from fine import *


def patch(args):
    key = (8, 23, 18)
    j, i, k = key
    path, L, M, b, c = args
    rid = wd / "build/fine" / f"8.23.18.{path}"
    dest = wd / "build/finish" / f"8.23.18.{path}.{L}.{M}.{b}.{c}"
    d, box, sf = current(key, path)
    V = np.load(str(rid) + ".npz")
    y, tau, rg = V["y"], V["t"], V["G"]
    X, E = ref(j, i, polar.start(key))
    speed.NAMES[0] = (2, L, M)
    speed.NAMES[1] = (3, L, M)
    params = setupcost(j, i, k, box, X, y, tau, False, [14, 7, 3, 2])
    y[dg : dg + 2] = np.array([b, c]) * 0.001
    obs = []
    for st, n in [(3, 600), (4, 1200), (4, 1800), (4, 2450)]:
        y, v, G = quick(j, box, y, st, n)
        a = cert(j, y, tau, params)
        val = law.score(d, box, a)
        obs.append(round(float(val), 7))
        if val > 0:
            dest.write_text(json.dumps(a, separators=(",", ":")))
            break
    print(path, L, M, b, c, obs, flush=True)


if __name__ == "__main__":
    os.environ["ENGINE"] = "dense.so"
    startlab()
    (wd / "build/finish").mkdir(exist_ok=True)
    js = [
        (p, *z)
        for p in ["111101", "111111", "1111"]
        for z in [(1.7, 0.7, 6.6, 6.4), (1.6, 0.8, 6.2, 5.6), (1.9, 0.65, 6.5, 5.0)]
    ]
    with mp.get_context("fork").Pool(7) as team:
        team.map(patch, js, chunksize=1)
