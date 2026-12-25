"""Refine close integer comparisons after a first covering sweep."""

from fill import *


def polish(job):
    j, prefix = job
    out = here / "build" / ("tree" + str(j))
    d, b, y = base(j)
    T = template(j)
    for k, i in enumerate(prefix):
        f = out / ("r" + prefix[:k])
        node = json.loads(f.read_text())
        if node[0] != "B":
            return
        _, t, v = node
        b = split(d, b, t, v)[int(i)]
        y = np.load(str(f) + ".npy")
    start = time.process_time()
    count = 0

    def visit(b, y, path):
        nonlocal count
        f = out / ("r" + path)
        if b is None:
            f.write_text('["E"]')
            return
        branch = None
        if f.exists():
            branch = json.loads(f.read_text())
            if branch[0] != "B":
                return
            y = np.load(str(f) + ".npy")
        if count >= int(os.getenv("NODES", 10)):
            return
        count += 1
        z = y.copy()
        q = -10
        result = -1
        for num, it in enumerate(
            [(0, 0, 1150, 1150, 480), (0, 0, 0, 1600, 1250), (0, 0, 0, 1300, 2200)]
        ):
            u, r = fit.optimize(j, z, b, it)
            if r[0] > q:
                q = r[0]
                z = u
            else:
                continue
            if q > 0.00008 or (q > -0.0007 and num >= 1):
                x = fit.vector(z)
                for hi, h in [(False, 98), (True, 68)] if q > 0.00125 else [(True, 72)]:
                    a = d.score(b, x, h, hi)
                    if a > 0:
                        f.write_text(json.dumps(["H" if hi else "L", h, x.tolist()]))
                        print(
                            j,
                            path,
                            "H" if hi else "L",
                            round(a / 2**52, 7),
                            round(time.process_time() - start, 2),
                            flush=True,
                        )
                        return
                    result = max(a / 2**52, result)
            if q < -0.0015 or (num == 1 and result < -0.00085):
                break
        print(j, path, "?", round(q, 7), round(result, 6), count, flush=True)
        if len(path) >= int(os.getenv("DEPTH", 17)):
            return
        if branch:
            _, t, v = branch
        else:
            _, t, v = rank(d, b, T)
            f.write_text(json.dumps(["B", t, v]))
        np.save(str(f) + ".npy", z)
        for i, c in enumerate(split(d, b, t, v)):
            visit(c, z, path + str(i))

    visit(b, y, prefix)


if __name__ == "__main__":
    jobs = []
    for s in sys.argv[1:]:
        j, *extra = s.split(":")
        j = int(j)
        for h in walk(j):
            if not extra or any(h.startswith(p) for p in extra):
                jobs.append((j, h[: int(os.getenv("FOLD", 12))]))
    kernel.init()
    kernel.init_fine()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(polish, sorted(set(jobs), key=lambda p: (len(p[1]), p[0], p[1])), chunksize=1)
    for j in cases:
        walk(j)
