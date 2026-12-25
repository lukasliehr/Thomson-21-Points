"""Look for terminal trees on a marked or weak hypothesis on one edge."""

from treefit import *

wave = int(os.getenv("WAVE", 1))


def centered(j):
    d, b, y = base(j)
    T = template(j)
    for t, k, v, node in json.loads((here / f"build/central{j}").read_text()):
        b = d.child(b, t, 1 - k, v, True)
    for step in range(1, wave):
        for f in sorted((here / "build").glob(f"wave{step}-{j}-*")):
            t, k, v, node = json.loads(f.read_text())
            b = d.child(b, t, 1 - k, v, True)
    return d, b, y, T


def tasks(j):
    d, b, y, T = centered(j)
    for t in range(210):
        if t != d.orbits[t][0] or not b[t][0] < 440000 < b[t][1]:
            continue
        if t in d.edges and T[t] > 0.54:
            yield j, t, 1, 440000, round(T[t], 4)
        if t not in d.edges and T[t] < 0.32:
            yield j, t, 0, 440000, round(T[t], 4)


def tree(arg):
    j, t, k, v, mu = arg
    d, b, y, T = centered(j)
    z = d.child(b, t, k, v)
    t0 = time.process_time()
    count = 0
    limit = int(os.getenv("NODES", 32))
    depth = int(os.getenv("DEPTH", 8))

    def solve(c, y, path):
        nonlocal count
        if c is None:
            return ["E"]
        if count >= limit:
            return
        count += 1
        best = -1e9
        score = -1
        proposal = y
        for num, it in enumerate(
            [(0, 300, 420, 130, 0), (0, 0, 730, 650, 160), (0, 0, 0, 780, 520)]
        ):
            u, r = fit.optimize(j, y, c, it)
            y = u
            if r[0] > best:
                proposal = u
                best = r[0]
            if r[0] < -0.0025:
                break
            if r[0] < 0.0003:
                continue
            x = fit.vector(u)
            h = 0 if r[0] > 0.008 else 85
            a = d.score(c, x, h)
            if a > 0:
                return ["L", h, x.tolist()]
            score = max(score, a / 2**52)
            if a < -0.0035 * 2**52:
                break
            if (num or wave >= 4) and a > -0.00195 * 2**52 and d.score(c, x, h, True) > 0:
                return ["H", h, x.tolist()]
        if not path:
            print("event", j, t, k, 440000, round(best, 6), flush=True)
        if len(path) >= depth or time.process_time() - t0 > float(os.getenv("BUDGET", 140)):
            return
        pool = []
        for i in d.edges:
            lo, hi = c[i]
            w = T[i]
            if lo < 500000 < hi:
                u = (
                    (470000 if w < 0.46 else 500000 if w < 0.56 else 540000)
                    if wave > 1
                    else (500000 if w < 0.56 else 530000)
                )
                if lo + 10000 < u < hi - 10000:
                    n = len(orbit(d, c, i))
                    priority = abs(w - 0.5) - 0.007 * n
                    if wave > 1:
                        adj, tar = set(pairs[i]), set(pairs[t])
                        priority -= 0.015 * len(tar & adj) + 0.006 * sum(
                            k in d.a[l] for k in adj for l in tar
                        )
                        if lo >= 440000 and w > 0.635:
                            priority += 0.14
                    pool.append((priority, i, u))
            if lo + 15000 < 440000 < hi - 15000:
                pool.append((0.7 + abs(w - 0.5), i, 440000))
            if lo + 15000 < 570000 < hi - 15000:
                pool.append((0.8 + abs(w - 0.5), i, 570000))
        if wave >= 3:
            pool = []
            for i in d.edges:
                l, h = c[i]
                w = T[i]
                for rank, v in enumerate(
                    [500000 if w < 0.56 else 530000, 470000, 580000, 390000, 620000, 440000, 650000]
                ):
                    if not l + 11000 < v < h - 11000:
                        continue
                    pr = rank + w
                    if rank == 0 and w > 0.66:
                        pr += 2
                    if rank == 2 and w > 0.67:
                        pr += 2
                    pool.append((pr, i, v))
        if wave >= 4:
            pool = []
            for i in d.edges:
                l, h = c[i]
                w = T[i]
                for rank, v in enumerate(
                    [510000 if w < 0.54 else 535000, 470000, 590000, 415000, 620000, 560000, 655000]
                ):
                    if not l + 11000 < v < h - 11000:
                        continue
                    pr = rank + abs(w - 0.52)
                    if rank == 0 and w > 0.67:
                        pr += 2
                    if rank == 2 and w > 0.67:
                        pr += 2
                    if w < 0.63:
                        pr -= 0.04 * sum(b0 in d.a[a0] for a0 in pairs[t] for b0 in pairs[i])
                    pool.append((pr, i, v))
        if not pool:
            return
        _, i, u = min(pool)
        c0, c1 = split(d, c, i, u)
        w0 = solve(c0, proposal, path + "0")
        if not w0:
            return
        w1 = solve(c1, proposal, path + "1")
        if not w1:
            return
        return ["B", i, u, w0, w1]

    result = solve(z, y, "")
    print(
        "closed" if result else "open",
        j,
        t,
        k,
        v,
        mu,
        "nodes",
        count,
        "cpu",
        round(time.process_time() - t0, 2),
        flush=True,
    )
    if result:
        (here / f"build/wave{wave}-{j}-{t}").write_text(
            json.dumps([t, k, v, result], separators=(",", ":"))
        )


if __name__ == "__main__":
    fit.setup()
    kernel.init()
    kernel.init_fine()
    jobs = sum([list(tasks(j)) for j in [3, 7, 8]], [])
    jobs.sort(key=lambda t: -abs(t[4] - 0.44))
    if wave == 3:
        jobs = [j for j in jobs if j[4] > 0.60 or j[4] < 0.25]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(tree, jobs, chunksize=1)
