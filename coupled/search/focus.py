from fill import *
import os


def refine(job):
    j, i, key = job
    out = here / f"build/tree{j}-{i}"
    d, b, old, seq = sub(j, i, key)
    T = template(j)
    t0 = time.process_time()
    tau = T[d.edges]
    y = (
        np.load(str(out / ("m" + key)) + ".npy")
        if (out / ("m" + key + ".npy")).exists()
        else start(old)
    )
    config(j, tau, [16, 9, 3, 7], True)
    count = 0

    def visit(c, y, path):
        nonlocal count
        f = out / ("r" + path)
        if c is None:
            f.write_text('["E"]')
            return True
        if count >= int(os.getenv("NODES", 26)):
            return False
        count += 1
        z = y.copy()
        best = -10.0
        sc = None
        for n, it in enumerate([(0, 220, 340, 160, 0), (0, 0, 500, 630, 360), (0, 0, 0, 910, 940)]):
            y, r = warm(j, y, c, it)
            if r[0] > best:
                best = r[0]
                z = y
            if r[0] < -0.002:
                break
            if r[0] < 0.0001:
                continue
            v = pack(j, tau, y)
            dep = 7 if r[0] > 0.0028 else 8
            sc, stats = scalar.verify(d, c, v, dep, 1.0e-6)
            if sc > 0:
                f.write_text(json.dumps(["Q", dep, 1.0e-6, v], separators=(",", ":")))
                print(j, i, path, "Q", round(sc, 7), round(time.process_time() - t0, 2), flush=True)
                return True
            if sc < -0.0025:
                break
        pool = []
        for t in d.edges:
            l, h = c[t]
            for k, v in enumerate([534000, 584000, 393000, 611000, 470000, 634000, 655000]):
                if not l + 11000 < v < h - 11000:
                    continue
                pr = k + abs(T[t] - 0.52)
                if T[t] > 0.66 and k < 2:
                    pr += 2
                if h <= 440000:
                    pr = 1.54
                pool.append((pr, t, v))
        if not pool or len(path) >= int(os.getenv("DEPTH", 23)):
            print(j, i, path, "open", best, sc, flush=True)
            return False
        _, t, v = min(pool)
        np.save(out / ("m" + path), z)
        np.save(str(f) + ".npy", z[:1391])
        f.write_text(json.dumps(["B", t, v]))
        print(j, i, path, "B", t, v, best, sc, flush=True)
        a, b = split(d, c, t, v)
        ok = visit(a, z, path + "0")
        return visit(b, z, path + "1") and ok

    print("DONE", j, i, key, visit(b, y, key), count, flush=True)


if __name__ == "__main__":
    init()
    scalar.init()
    jobs = [
        (j, i, s)
        for j, i in menu()
        if len(patterns[str(j)]["changes"][i]) == 4
        for s in holes(j, i)
    ]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(refine, sorted(jobs, key=lambda p: len(p[2])), chunksize=1)
