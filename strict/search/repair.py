from highrun import *


def polish(j, i, b, y, tau, G, level):
    d = data[j][0]
    ans = None
    best = -1
    c0 = 0
    for st, count in (
        [(4, 440), (4, 655), (3, 290)] if not level else [(3, 180), (4, 380), (4, 740)]
    ):
        y0, c, g = remesh.refine(j, b, y, G, st, count)
        v = lifted(j, y0, tau)
        if c < best - 0.00002:
            continue
        s, stats = high.score(d, b, v, 10, 5e-8)
        if s > 0:
            return True, s, ["P", 10, 5e-8, v]
        if s > best:
            ans = (y0, g)
            best = s
        y, G = ans
        if best < -0.00047:
            break
    return False, best, ans


def options(d, c, rg):
    out = []
    for k, t in enumerate(d.edges):
        l, h = c[t]
        if h - l <= 5000:
            continue
        X, Y = rg[k].T
        for p, tol in [(1.0, 4e-6), (0.7, 1.8e-5), (0.38, 8e-5), (0.18, 0.0003)]:
            v = X[Y <= Y.min() + tol]
            a, z = v.min(), v.max()
            if z - a < 0.004:
                continue
            val = round((a + z) * 5000) * 100
            if l + 1500 < val < h - 1500:
                out.append(((z - a) * p, t, int(val)))
    if not out:
        return [(0, t, (c[t][0] + c[t][1]) // 2) for t in d.edges if c[t][1] - c[t][0] > 10000]
    return sorted(out, reverse=True)


def fix(key):
    j, i, path = key
    f = name(j, i, path)
    if f.exists():
        return True
    d, b, x = get(j, i, path)
    sf = np.load(str(f) + ".state.npz")
    y, tau, rg = sf["y"], sf["t"], sf["G"]
    t0 = time.process_time()
    models.config(j, tau, [9, 5, 3, 2], True)
    budget = int(os.getenv("NODES", 18))
    n = 0
    hist = []

    def visit(c, z, g, l):
        nonlocal n
        if not c:
            return ["E"]
        if n >= budget or l > 12:
            return
        n += 1
        ok, s, ans = polish(j, i, c, z, tau, g, l)
        hist.append(round(s * 1.0e6))
        if ok:
            return ans
        y1, G = ans
        opts = options(d, c, G)
        if not opts:
            return
        _, u, v = opts[0]
        L, R = branches.children(d, c, u, v)
        w = visit(L, y1, G, l + 1)
        if w:
            r = visit(R, y1, G, l + 1)
            if r:
                return ["B", int(u), int(v), w, r]

    node = visit(b, y, rg, 0)
    if node:
        save(j, i, path, node)
    print(
        " ".join(
            map(
                str,
                [j, i, path, int(node is not None), n, hist, round(time.process_time() - t0, 2)],
            )
        ),
        flush=True,
    )
    return node is not None


if __name__ == "__main__":
    setup()
    js = []
    for arg in sys.argv[1:]:
        j, i = map(int, arg.split("."))
        js += [
            (j, i, key) for key in need(j, i) if Path(str(name(j, i, key)) + ".state.npz").exists()
        ]
    print("Paths", len(js), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        rep = team.map(fix, js, chunksize=1)
    print("Success", sum(rep), "of", len(js))
