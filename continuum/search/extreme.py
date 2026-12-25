"""Small binary covers on selected exact contact hypotheses."""

from contactfit import *
from treefit import split


def branch(job):
    j, S = job
    root = folder / str(j) / ("c" + "-".join(map(str, S)))
    save = root.with_suffix(".json")
    if save.exists():
        return True
    y = np.load(root.with_suffix(".npy"))
    d, b, keys = data[j]
    c = exact(d, b, S)
    T = templates[j]
    count = 0
    limit = int(os.getenv("NODES", 14))
    t0 = time.process_time()

    def solve(b, y, depth):
        nonlocal count
        if b is None:
            return ["E"]
        if count >= limit:
            return
        count += 1
        z = y.copy()
        best = -1
        for num, it in enumerate(
            ([(0, 0, 800, 850, 400)] if depth == 0 else [(0, 245, 330, 125, 0)])
            + [(0, 0, 880, 730, 250), (0, 0, 0, 920, 650)]
        ):
            y, r = fit.optimize(j, y, b, it)
            if r[0] > best:
                best = r[0]
                z = y
            if r[0] < -0.00175:
                break
            if r[0] < 0.00015:
                continue
            x = fit.vector(y)
            cap = 0 if r[0] > 0.007 else 95
            score = d.score(b, x, cap)
            if score > 0:
                return ["L", cap, x.tolist()]
            if score < -0.0032 * 2**52:
                break
            if score > -0.00165 * 2**52 and d.score(b, x, 95, True) > 0:
                return ["H", 95, x.tolist()]
        if depth >= int(os.getenv("DEPTH", 13)):
            return
        options = []
        for t in d.edges:
            l, h = b[t]
            q = d.opp[d.edges.index(t)]
            target = T[t]
            for ii, a in enumerate(
                (
                    525000 if target < 0.55 else 550000,
                    585000,
                    390000,
                    615000,
                    475000,
                    655000,
                    695000,
                )
            ):
                if not l + 15500 < a < h - 15500:
                    continue
                priority = ii + target
                if q in S:
                    priority += 1
                if target > 0.66 and ii < 2:
                    priority += 2
                if h <= 440000:
                    priority = 1.5 + abs(target - 0.53)
                options.append((priority, t, a))
        if not options:
            return
        _, t, v = min(options)
        l, h = split(d, b, t, v)
        left = solve(l, z, depth + 1)
        if not left:
            return
        right = solve(h, z, depth + 1)
        if right:
            return ["B", t, v, left, right]

    node = solve(c, y, 0)
    if node:
        save.write_text(json.dumps(node, separators=(",", ":")))
    print(j, S, "pass" if node else "open", count, round(time.process_time() - t0, 3), flush=True)
    return bool(node)


if __name__ == "__main__":
    data = inputs()
    sets = patterns()
    templates = {j: template(j) for j in data}
    fit.setup()
    kernel.init()
    kernel.init_fine()
    jobs = []
    for j, (d, b, keys) in data.items():
        rep = sorted({min(images(d, b, S)) for S in sets[j]})
        for S in rep:
            if not (folder / str(j) / ("c" + "-".join(map(str, S)) + ".json")).exists():
                jobs.append((j, S))

    def score(p):
        j, S = p
        d, _, _ = data[j]
        deg = [sum(i in pairs[t] for t in (set(d.edges) ^ set(S))) for i in range(21)]
        m = sum(x not in d.edges for x in S)
        return max(10 * (len(S) - 4), 10 * (m - 2), 5 * (deg.count(4) - 2), m * 2 + len(S) - 5)

    jobs = sorted(
        [p for p in jobs if score(p) >= int(os.getenv("MIN_SCORE", 5))], key=score, reverse=True
    )
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 12))) as team:
        report = team.map(branch, jobs, chunksize=1)
    print(len(jobs), "compared", sum(report), "closed", flush=True)
