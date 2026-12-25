"""Refit difficult open leaves, then adaptively extend their trees."""

from treefit import *
from collections import Counter

cases = [2, 5, 12]


def walk(j, read_only=False):
    first = here / "build" / ("tree" + str(j))
    holes = []
    leaves = []

    def visit(path):
        file = first / ("r" + path)
        if not file.exists():
            holes.append(path)
            return
        r = json.loads(file.read_text())
        if r[0] == "B":
            for i in "01":
                visit(path + i)
        else:
            leaves.append(path)

    visit("")
    print(
        j,
        len(leaves),
        "proved leaves, gaps",
        len(holes),
        Counter(map(len, holes)),
        sorted(holes, key=len)[:10],
        flush=True,
    )
    return holes


def repair(job):
    j, prefix = job
    out = here / "build" / ("tree" + str(j))
    d, b, y = base(j)
    T = template(j)
    for k, i in enumerate(prefix):
        f = out / ("r" + prefix[:k])
        _, t, v = json.loads(f.read_text())
        b = split(d, b, t, v)[int(i)]
        y = np.load(str(f) + ".npy")
    start = time.process_time()
    count = 0

    def visit(b, y, path):
        nonlocal count
        f = out / ("r" + path)
        if f.exists():
            return
        if b is None:
            f.write_text('["E"]')
            return
        if count >= int(os.getenv("NODES", 26)):
            return
        count += 1
        z, r = fit.optimize(j, y, b, (0, 260, 350, 120, 0))
        result = None
        if r[0] > -0.004 or (len(path) >= 11 and len(path) == len(prefix)) or len(path) >= 15:
            xx = [(z, r)]
            if r[0] < 0.006:
                xx.append(fit.optimize(j, z, b, (0, 0, 660, 570, 100)))
            z, r = max(xx, key=lambda item: item[1][0])
            if r[0] > -0.0008 or len(path) >= 10:
                h = 115 if r[0] < 0.007 else 0
                x = fit.vector(z)
                sc = d.score(b, x, h) / 2**52
                if -0.0035 < sc <= 0 or (sc <= 0 and len(path) >= 12):
                    # An extra pass is useful when the active face set changed.
                    u, r1 = fit.optimize(j, z, b, (0, 0, 880, 940, 460))
                    x1 = fit.vector(u)
                    s = d.score(b, x1, 98) / 2**52
                    if s > sc:
                        sc = s
                        x = x1
                        h = 98
                        z = u
                high = False
                if -0.00235 < sc <= 0:
                    val = d.score(b, x, 70, True) / 2**52
                    if val > 0:
                        sc = val
                        high = True
                        h = 70
                if sc > 0:
                    f.write_text(json.dumps(["H" if high else "L", h, x.tolist()]))
                    print(
                        j,
                        path,
                        "H" if high else "L",
                        round(sc, 7),
                        round(time.process_time() - start, 2),
                        flush=True,
                    )
                    return
                result = round(sc, 6)
        if len(path) >= int(os.getenv("DEPTH", 16)):
            print(j, path, "O", result, flush=True)
            return
        _, t, v = rank(d, b, T)
        np.save(str(f) + ".npy", z)
        f.write_text(json.dumps(["B", t, v]))
        print(j, path, "B", t, v, round(r[0], 6), result, flush=True)
        for i, c in enumerate(split(d, b, t, v)):
            visit(c, z, path + str(i))

    visit(b, y, prefix)


if __name__ == "__main__":
    jobs = []
    if sys.argv[1] == "list":
        for j in cases:
            walk(j)
        sys.exit(0)
    for s in sys.argv[1:]:
        j, *extra = s.split(":")
        j = int(j)
        for h in walk(j):
            if (not extra or any(h.startswith(p) for p in extra)) and len(h) >= int(
                os.getenv("MINLEN", 0)
            ):
                jobs.append((j, h))
    kernel.init()
    kernel.init_fine()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(repair, sorted(jobs, key=lambda p: len(p[1])), chunksize=1)
    for j in cases:
        walk(j)
