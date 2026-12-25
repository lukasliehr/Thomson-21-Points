"""Close the residual sides by unrestricted two-child tests."""

from redirect import *


def finish(job):
    j, prefix = job
    d, b, y, T = subbox(j, prefix)
    file = here / "build" / f"side{j}-{prefix}"
    if file.exists():
        return
    steps = json.loads(file.with_suffix(".partial").read_text())
    for t, v, node in steps:
        b = split(d, b, t, v)[1]
    y = np.load(str(file) + ".npy")
    start = time.process_time()
    count = 0
    bestcase = 0

    def trial(c, y, path):
        nonlocal count
        if c is None:
            return ["E"]
        if count > int(os.getenv("NODES", 85)):
            return
        count += 1
        z = y.copy()
        q = -10
        result = -1
        for num, it in enumerate(
            (
                [(0, 0, 1000, 1200, 680), (0, 0, 0, 2000, 1600)]
                if not path
                else [(0, 370, 580, 230, 0), (0, 0, 920, 920, 370), (0, 0, 0, 1100, 1020)]
            )
        ):
            u, r = fit.optimize(j, z, c, it)
            if r[0] > q:
                q = r[0]
                z = u
            else:
                continue
            if q > 0.0001 or (q > -0.0007 and num >= 1):
                x = fit.vector(z)
                for hi, h in [(False, 92), (True, 95)] if q > 0.001 else [(True, 87)]:
                    a = d.score(c, x, h, hi)
                    if a > 0:
                        print(
                            j,
                            prefix,
                            path or "-",
                            "H" if hi else "L",
                            round(a / 2**52, 7),
                            round(time.process_time() - start, 2),
                            flush=True,
                        )
                        return ["H" if hi else "L", h, x.tolist()]
                    result = max(a / 2**52, result)
                    if result < -0.0025:
                        break
            if q < -0.0020 or (num == 1 and result < -0.00185):
                break
        pool = []
        for t in d.edges:
            l, h = c[t]
            for k, v in enumerate(
                (
                    [440000, 570000, 390000, 615000, 630000]
                    if j == 2
                    else [470000, 580000, 390000, 600000, 620000, 645000, 440000]
                )
            ):
                if not l + 11000 < v < h - 11000:
                    continue
                if k == 1 and T[t] < 0.5:
                    value = -2.0
                elif k == 1 and T[t] < 0.645:
                    value = -1.0
                else:
                    value = k + T[t]
                pool.append((value, t, v))
        if not pool or len(path) >= 18:
            print(j, prefix, path, "open", q, result, flush=True)
            return
        _, t, v = min(pool)
        print(j, prefix, path or "-", "B", t, v, round(q, 7), round(result, 6), count, flush=True)
        a, b = split(d, c, t, v)
        left = trial(a, z, path + "0")
        if not left:
            return
        right = trial(b, z, path + "1")
        if not right:
            return
        return ["B", t, v, left, right]

    node = trial(b, y, "")
    if not node:
        print(j, prefix, "FAILED", count, flush=True)
        return
    for t, v, lower in reversed(steps):
        node = ["B", t, v, lower, node]
    (file.with_name("alt" + file.name) if os.getenv("ALT") else file).write_text(
        json.dumps(node, separators=(",", ":"))
    )
    print(j, prefix, "CLOSED", count, round(time.process_time() - start, 2), flush=True)


if __name__ == "__main__":
    kernel.init()
    kernel.init_fine()
    fit.setup()
    jobs = []
    for f in (here / "build").glob("side*.partial"):
        j, w = f.stem[4:].split("-")
        if not f.with_suffix("").exists() and (not sys.argv[1:] or w in sys.argv[1:]):
            jobs.append((int(j), w))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(finish, sorted(jobs), chunksize=1)
