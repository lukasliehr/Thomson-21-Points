"""Refine the worst certified bounds with short interval trees."""

from lower import *
from treefit import split


def solve(item):
    j, i, S, old = item
    d, b, kk = data[j]
    b = exact(d, b, S)
    y = np.load(str(outdir / f"{j}.{i}") + ".npy")
    T = templates[j]
    count = 0
    limit = int(os.getenv("NODES", 65))
    t0 = time.process_time()
    target = float(os.getenv("TARGET", "-.0215"))

    def check(c, y, hi=False):
        x = fit.vector(y)
        r = d.score(c, x, 96, hi) / (2**28 * int(x[991]))
        return r, ["H" if hi else "L", 96, x.tolist()]

    def visit(c, y, level):
        nonlocal count
        if c is None:
            return 1.0, ["E"]
        if count >= limit:
            return (-5, None)
        count += 1
        val = -5
        node = None
        best = -99
        z = y
        for num, it in enumerate(
            ([(0, 0, 850, 870, 450)] if level == 0 else [(0, 270, 380, 170, 0)])
            + [(0, 0, 760, 650, 340), (0, 0, 0, 920, 730)]
        ):
            y, r = fit.optimize(j, y, c, it)
            if r[0] > best:
                best = r[0]
                z = y
            if r[0] < target - 0.002:
                break
            if r[0] < target - 0.0001:
                continue
            v, leaf = check(c, y)
            if v > val:
                val = v
                node = leaf
            if val > target:
                return val, node
            if v > target - 0.0019 and num >= 1:
                v, leaf = check(c, y, True)
                if v > val:
                    val = v
                    node = leaf
                if val > target:
                    return val, node
        if count == limit or level >= int(os.getenv("DEPTH", 9)):
            if not node:
                val, node = check(c, z)
            return val, node
        opts = []
        for t in d.edges:
            l, h = c[t]
            for k, v in enumerate(
                [508000 if T[t] < 0.55 else 548000, 585000, 389000, 612000, 475000, 652000]
            ):
                if not l + 15500 < v < h - 15500:
                    continue
                pr = k + abs(T[t] - 0.52)
                if T[t] > 0.65:
                    pr += 0.8
                if h <= 440000:
                    pr = 0.35 + abs(T[t] - 0.5)
                opts.append((pr, t, v))
        if not opts:
            return check(c, z)
        _, t, v = min(opts)
        l, h = split(d, c, t, v)
        v1, p = visit(l, z, level + 1)
        v2, q = visit(h, z, level + 1)
        if p and q and min(v1, v2) > val:
            return min(v1, v2), ["B", t, v, p, q]
        if not node:
            return check(c, z)
        return val, node

    v, tree = visit(b, y, 0)
    if v > old:
        (outdir / f"{j}.{i}").write_text(json.dumps(tree, separators=(",", ":")))
    print(
        j,
        i,
        round(old, 7),
        round(max(old, v), 7),
        count,
        round(time.process_time() - t0, 2),
        flush=True,
    )


if __name__ == "__main__":
    data = inputs()
    templates = {j: template(j) for j in data}
    gaps = {
        (int(j), int(i)): float(v)
        for j, i, v in [line.split() for line in (here / "lower.log").read_text().splitlines()]
    }
    jobs = [
        (j, i, s, gaps[j, i])
        for j, i, s in startpoints()
        if gaps[j, i] <= float(os.getenv("TARGET", "-.0215"))
    ]
    jobs.sort(key=lambda t: t[-1])
    print(len(jobs), "jobs", flush=True)
    fit.setup()
    kernel.init()
    kernel.init_fine()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        team.map(solve, jobs, chunksize=1)
