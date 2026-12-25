"""Generate adaptive covers using a small number of split diagonals."""

from grow import *
from harvest import take
import random


def base(j):
    d = Domain(j)
    b = d.root
    steps = take(j)
    for t, k, v, x, z, *_ in steps:
        b = d.child(b, t, 1 - k, v, True)
    y = np.load(here / f"build/top{j}.npy")
    return d, b, y


def orbit(d, b, t):
    return sorted({g[t] for g in d.perms if all(b[i] == b[g[i]] for i in range(210))})


def split(d, b, t, v):
    c = d.child(b, t, 1, v)
    u = [p.copy() for p in b]
    for i in orbit(d, b, t):
        u[i][0] = v
    return c, u if d.refine(u) else None


def rank(d, b, T):
    cand = []
    for t in d.edges:
        lo, hi = b[t]
        if hi - lo < 55000:
            continue
        mu = T[t] * 1e6
        if lo < 440000 and hi > 540000:
            v = 490000 if mu < 485000 else 510000
            weight = 8 - abs(mu - 530000) / 80000
        elif lo < 410000 and hi >= 460000:
            v = 420000
            weight = 4 - abs(mu - 430000) / 110000
        elif lo >= 440000 and hi > 655000 and mu < 620000 and lo < 580000:
            v = 590000
            weight = 3 - abs(mu - 570000) / 100000
        else:
            v = max(lo + 45000, min(hi - 45000, int(round(mu / 10000)) * 10000))
            weight = (hi - lo) / 130000 - abs(mu - v) / 110000
        if not lo + 19000 < v < hi - 19000:
            continue
        n = len(orbit(d, b, t))
        cand.append((weight + 0.35 * n, t, v))
    return max(cand, default=None)


def solve(j, limit, depth_limit, sub="", reset=False):
    d, b, y = base(j)
    T = template(j)
    out = here / "build" / ("tree" + str(j))
    out.mkdir(exist_ok=True)
    t0 = time.process_time()
    count = [0, 0, 0, 0]
    fast = os.getenv("FAST")

    def visit(b, y, path):
        if not (path.startswith(sub) or sub.startswith(path)):
            return
        file = out / ("r" + path)
        if file.exists() and not reset:
            r = json.loads(file.read_text())
            if r[0] == "L":
                return
            if r[0] == "B":
                _, t, v = r
                z = np.load(str(file) + ".npy")
                for i, c in enumerate(split(d, b, t, v)):
                    visit(c, z, path + str(i))
                return
        if b is None:
            file.write_text('["E"]')
            return
        if count[0] >= limit:
            return
        count[0] += 1
        z, r = fit.optimize(j, y, b, (0, 200, 270, 100, 0) if fast else (0, 420, 360, 0, 0))
        result = None
        if r[0] > (-0.001 if fast else -0.004) or len(path) >= depth_limit:
            if r[0] < 0.007:
                z, r = fit.optimize(j, z, b, (0, 0, 400, 320, 0) if fast else (0, 0, 820, 460, 0))
            if r[0] > (0.0008 if fast else 0.0001) or len(path) >= depth_limit:
                x = fit.vector(z)
                h = 75 if r[0] < 0.007 else 0
                result = d.score(b, x, h) / 2**52
                if -0.003 < result <= 0:
                    u, r1 = fit.optimize(
                        j, z, b, (0, 0, 470, 610, 240) if fast else (0, 0, 900, 930, 350)
                    )
                    x1 = fit.vector(u)
                    z1 = d.score(b, x1, 92) / 2**52
                    if z1 > result:
                        z = u
                        x = x1
                        result = z1
                        h = 92
                if result > 0:
                    file.write_text(json.dumps(["L", h, x.tolist()]))
                    count[1] += 1
                    print(
                        j,
                        path or "-",
                        "L",
                        round(result, 6),
                        count,
                        round(time.process_time() - t0, 2),
                        flush=True,
                    )
                    return
        print(j, path or "-", "B", round(r[0], 6), result, rank(d, b, T), flush=True)
        if len(path) >= depth_limit:
            count[2] += 1
            return
        _, t, v = rank(d, b, T)
        np.save(str(file) + ".npy", z)
        file.write_text(json.dumps(["B", t, v]))
        count[3] += 1
        for i, c in enumerate(split(d, b, t, v)):
            visit(c, z, path + str(i))

    visit(b, y, "")
    print(j, sub, "done", count, round(time.process_time() - t0, 2), flush=True)


def one(job):
    j, sub = job.split(":") if ":" in job else (job, "")
    solve(int(j), int(os.getenv("LIMIT", 100)), int(os.getenv("DEPTH", 10)), sub)


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(one, sys.argv[1:], chunksize=1)
