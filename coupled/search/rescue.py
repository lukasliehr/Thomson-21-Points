from anchor import *


def controls(j, i, b):
    d = data[j][0]
    X, loss = center(j, i, b)
    val = dict(zip(d.edges, X))
    return val, loss


def job(arg):
    j, i, key = arg
    t = time.process_time()
    out = here / f"build/tree{j}-{i}"
    d, b, y, seq = sub(j, i, key)
    T = template(j)
    h, loss = controls(j, i, b)
    tau = T[d.edges]
    sy = out / ("u" + key + "-0.npy")
    if not sy.exists():
        sy = out / ("m" + key + ".npy")
    y0 = np.load(sy) if sy.exists() else start(y)
    config(j, tau, [16, 9, 3, 7], True)
    count = 0

    def visit(c, z, p, level):
        nonlocal count
        f = out / ("r" + p)
        if c is None:
            f.write_text('["E"]')
            return True
        if count >= int(os.getenv("NODES", 42)):
            return False
        count += 1
        best = -100
        u = z
        sc = None
        if level > 0:
            for n, it in enumerate(
                [(0, 180, 270, 120, 0), (0, 0, 670, 530, 115), (0, 0, 0, 820, 570)]
            ):
                z, r = warm(j, z, c, it)
                if r[0] > best:
                    best = r[0]
                    u = z
                if r[0] < -0.0017:
                    break
                if r[0] < 0.00012:
                    continue
                v = pack(j, tau, z)
                sc, m = scalar.verify(d, c, v, 8, 1.0e-6)
                if sc > 0:
                    f.write_text(json.dumps(["Q", 8, 1.0e-6, v], separators=(",", ":")))
                    print(j, i, p, "Q", round(sc, 7), round(time.process_time() - t, 2), flush=True)
                    return True
                if sc < -0.0025:
                    break
        pool = []
        for a in d.edges:
            l, r = c[a]
            for k, val in enumerate(
                [520000 if h[a] < 0.55 else 555000, 585000, 390000, 615000, 475000, 650000]
            ):
                if not l + 11000 < val < r - 11000:
                    continue
                pr = k + abs(h[a] - 0.52)
                if h[a] > 0.655 and k < 2:
                    pr += 2
                if r <= 440000:
                    pr = 1.6
                pool.append((pr, a, val))
        if not pool or level >= 12:
            print(j, i, p, "open", best, sc, flush=True)
            np.save(out / ("m" + p), u)
            return False
        _, a, v = min(pool)
        np.save(out / ("m" + p), u)
        np.save(str(f) + ".npy", u[:1391])
        f.write_text(json.dumps(["B", a, v]))
        print(j, i, p, "B", a, v, round(best, 6), sc, flush=True)
        l, r = split(d, c, a, v)
        ok = visit(l, u, p + "0", level + 1)
        return visit(r, u, p + "1", level + 1) and ok

    print("DONE", j, i, key, visit(b, y0, key, 0), count, flush=True)


if __name__ == "__main__":
    init()
    scalar.init()
    with mp.get_context("fork").Pool(3) as team:
        team.map(job, [(8, 91, k) for k in holes(8, 91)])
