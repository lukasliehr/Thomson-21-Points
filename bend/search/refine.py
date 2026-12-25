from charge import *
import law
from strict.search.repair import options


def factor(x):
    return int(round(x * 10**6))


def fn(j, i, k):
    return wd / "build/charge" / f"{j}.{i}.{k}"


def initial(j, i, k, b, x):
    X, E = ref(j, i, b)
    d = data[j][0]
    tau = (X @ X.T)[I, J][d.edges]
    z, q = cost(highfit.old, j, b, x, [0, 0, 410, 590, 340])
    w = seed(z, X, 0.075)
    w, r = cost(highfit.hsp, j, b, w, [0, 0, 0, 990, 820])
    rg = remesh.regime(highfit.hsp, 4, 41)
    y = np.r_[w, models.start(z)[1391:]]
    return X, E, y, tau, rg


def getrow(j, i, k):
    if i in (71, 72):
        d, b, x = get(j, i, k)
        sf = np.load(str(fn(j, i, k)) + ".npz")
        X, E = ref(j, i, b)
        return b, X, E, sf["y"], sf["t"], sf["G"]
    d = data[j][0]
    k = int(k)
    b = cases.original(j, i, sub[j, i, k])
    assert d.refine(b)
    return b, *initial(j, i, k, b, problem(j, i)[2])


def node(j, params, y, tau, depth=10):
    return ["T", depth, 7e-8, lifted(j, y, tau), params]


def solve(key):
    j, i, k, t, amt, l, m = key
    dest = wd / "build" / os.getenv("NAME", "fix") / f"{j}.{i}.{k}.{t}.{amt}.{l}.{m}"
    if dest.exists():
        return True
    b, X, E, y, tau, rg = getrow(j, i, k)
    d = data[j][0]
    pr, params = argpack(j, i, b, X, t, amt, l, m)
    trial.lib.price(pr.ctypes.data)
    models.config(j, tau, [13, 6, 3, 2], True)
    obs = []
    best = -1
    t0 = time.process_time()
    sched = [(3, 360), (4, 815), (4, 1090), (4, 1250), (4, 1710), (4, 1940)]
    if i in (71, 72):
        sched = sched[:4]
    for st, n in sched:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        if v < best - 0.0001:
            continue
        obs.append(round(v, 7))
        if v < -0.00025 and n < sched[-1][-1]:
            continue
        u = node(j, params, y, tau)
        val = float(law.score(d, b, u))
        obs.append(round(val, 7))
        if val > 0:
            dest.write_text(json.dumps(u, separators=(",", ":")))
            best = val
            break
        if val > best:
            best = val
            keep = y.copy(), rg.copy()
    if not dest.exists() and best > -1:
        np.savez(str(dest) + ".npz", y=keep[0], G=keep[1], t=tau, pr=pr)
    print(
        *key,
        int(dest.exists()),
        round(best, 8),
        round(E, 6),
        list(map(float, obs)),
        round(time.process_time() - t0, 1),
        flush=True,
    )
    return dest.exists()


def prep():
    global sub
    config()
    law.init()
    sub = {(j, i, k): b for j, i, k, b in cases.labels()}
    (wd / "build" / os.getenv("NAME", "fix")).mkdir(exist_ok=True)


if __name__ == "__main__":
    prep()
    if "large" in sys.argv:
        jobs = [
            (j, i, k, t, amt, 1, 1)
            for j, i, k in [(3, 77, 2), (8, 23, 24), (8, 23, 30)]
            for t, amt in [(7, 2.4), (7, 5), (11, 2.2)]
        ]
    else:
        z = [
            (int(j), int(i), k)
            for j, i, k, v in [x.split() for x in (wd / sys.argv[1]).read_text().splitlines()]
            if float(v) <= 0
        ]
        jobs = [
            (*item, t, amt, l, m)
            for item in z
            for t, amt, l, m in (
                [(7, 2.4, 1, 1), (7, 3.8, 1, 1), (11, 1.5, 1, 1), (7, 3.5, 1.8, 0.65)]
                if item[-1].endswith("11110")
                else [(7, 2.4, 1, 1), (7, 3.5, 1, 1)]
            )
        ]
    print("jobs", len(jobs))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 9))) as team:
        team.map(solve, jobs, chunksize=1)
