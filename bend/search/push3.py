from fine import *


def subgo(arg):
    k, path, n = arg
    key = (3, 77, k)
    j, i, _ = key
    dest = wd / "build/finish" / f"3.77.{k}.{path}.s{n}"
    if dest.exists():
        return True
    d, b, p = current(key, path)
    if not b:
        dest.write_text('["E"]')
        return True
    if n < 3 and k == 2:
        data0 = np.load(wd / "build/finish" / f"3.77.{k}.0111.1.7.0.7.6.6.6.4.npz")
        y, tau, X = data0["y"], data0["t"], data0["X"]
        params = setupcost(
            j, i, k, b, X, y, tau, False, [[14, 7, 3, 2], [9, 4, 2, 1], [18, 10, 6, 3]][n]
        )
    else:
        y, tau, _, _, _ = loadroot(key, p)
        X, E = ref(j, i, polar.start(key))
        params = setupcost(j, i, k, b, X, y, tau, True, [13, 6, 3, 2])
        if n == 1:
            y[dg : dg + 2] = 0.0065
        if n == 2:
            y[dg : dg + 2] = 0.003
        if n == 4:
            y[dg : dg + 2] = 0.0056
    best = -1
    obs = []
    for st, u in [(4, 810), (4, 1600), (4, 2700), (3, 1350), (4, 2510)]:
        y, v, rg = quick(j, b, y, st, u)
        a = cert(j, y, tau, params)
        val = float(law.score(d, b, a))
        obs.append(round(val, 7))
        if val > best:
            best = val
        if val > 0:
            dest.write_text(json.dumps(a, separators=(",", ":")))
            break
        if u > 1400 and val < -0.00044:
            break
    print(k, path, n, round(best, 7), obs, flush=True)


if __name__ == "__main__":
    os.environ["ENGINE"] = "dense.so"
    startlab()
    jobs = [(2, p, n) for p in ["0111", "01110", "01111"] for n in [0, 1, 2]] + [
        (5, p, n) for p in ["011101110", "011101111", "01110111"] for n in [0, 1, 2]
    ]
    with mp.get_context("fork").Pool(10) as team:
        team.map(subgo, jobs, chunksize=1)
