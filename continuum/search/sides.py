"""One-sided refinements of a hard subtree. Save a proposal only if the cover closes."""

from redirect import *


def narrow(job):
    j, prefix = job
    d, b, y, T = subbox(j, prefix)
    y, r = fit.optimize(j, y, b, (0, 650, 750, 530, 250))
    print(j, prefix, "begin", round(r[0], 6), flush=True)
    st = time.process_time()
    count = 0
    file = here / "build" / f"side{j}-{prefix}"
    todo = [t for t in sorted(d.edges, key=lambda p: T[p]) if T[t] >= 0.60]
    steps = []

    def assess(y, b, r, full=False):
        nonlocal count
        best = -1
        for sch in [None, (0, 0, 850, 710, 400), (0, 0, 0, 1300, 960)]:
            if sch is not None:
                if r < (-0.004 if full else -0.0018):
                    break
                u, s = fit.optimize(j, y, b, sch)
                if s[0] < r - 0.0003:
                    break
                y = u
                r = s[0]
            if r < 0.00015:
                continue
            x = fit.vector(y)
            h = 98 if r < 0.007 else 0
            val = d.score(b, x, h) / 2**52
            best = max(best, val)
            if val > 0:
                count += 1
                return ["L", h, x.tolist()], y, val
            if val > -0.00165 and sch and (full or sch[3] == 1300):
                val = d.score(b, x, h, True) / 2**52
                if val > 0:
                    count += 1
                    return ["H", h, x.tolist()], y, val
                best = max(best, val)
            if val < -0.003 and not full:
                break
        return None, y, best

    def final(leaf):
        for t, v, L in reversed(steps):
            leaf = ["B", t, v, L, leaf]
        file.write_text(json.dumps(leaf, separators=(",", ":")))
        print(j, prefix, "CLOSED", count, round(time.process_time() - st, 2), flush=True)

    for gap in [82000, 55000, 109000]:
        num = 0
        for t in todo:
            v = int(round((T[t] * 1e6 - gap) / 5000)) * 5000
            if not b[t][0] + 19000 < v < b[t][1] - 10000:
                continue
            if time.process_time() - st > float(os.getenv("BUDGET", 80)):
                break
            c, up = split(d, b, t, v)
            if c is None:
                node = ["E"]
            else:
                z, s = fit.optimize(j, y, c, (0, 340, 440, 120, 0))
                node, _, val = assess(z, c, s[0])
            if not node:
                continue
            steps.append((t, v, node))
            print(j, prefix, "cut", t, v, round(val, 6), count, flush=True)
            b = up
            if b is None:
                final(["E"])
                return
            num += len(d.orbits[t])
            if num >= 4:
                num = 0
                y, r = fit.optimize(j, y, b, (0, 0, 810, 530, 150))
                print(j, prefix, "root", round(r[0], 6), flush=True)
                if r[0] > 0.0001:
                    leaf, y, val = assess(y, b, r[0], True)
                    if leaf:
                        final(leaf)
                        return
    y, r = fit.optimize(j, y, b, (0, 0, 1190, 1350, 550))
    leaf, y, val = assess(y, b, r[0], True)
    if leaf:
        final(leaf)
        return
    print(j, prefix, "END", len(steps), r[0], val, round(time.process_time() - st, 2), flush=True)
    file.with_suffix(".partial").write_text(json.dumps(steps, separators=(",", ":")))
    np.save(str(file) + ".npy", y)


if __name__ == "__main__":
    kernel.init()
    kernel.init_fine()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(
            narrow, [(int(x.split(":")[0]), x.split(":")[1]) for x in sys.argv[1:]], chunksize=1
        )
