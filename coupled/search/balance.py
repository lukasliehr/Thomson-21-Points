"""Propose cuts where an edge has widely separated competing face minima."""

from floorfit import *

target = float(os.getenv("GOAL", "-.01650"))
place = here / "build/progress"
stage = here / "build" / os.getenv("DATE", "balance")


def setup():
    os.environ["FITTER"] = str(here / "build/spread.so")
    fit.setup()
    kernel.init()
    kernel.init_fine()
    scalar.init()
    fit.fit.getspread.argtypes = [ct.c_void_p, ct.c_int]
    fit.fit.getspread.restype = None


def spread(st):
    x = np.zeros((57, [15, 19, 25, 31, 41][st], 2))
    fit.fit.getspread(x.ctypes.data, st)
    return x


def opts(d, b, arr):
    pool = []
    for k, t in enumerate(d.edges):
        l, h = b[t]
        if h - l <= 38000:
            continue
        X, Y = arr[k].T
        for p, tol in [(1.0, 0.000011), (0.72, 0.000041), (0.47, 0.000130), (0.32, 0.00033)]:
            v = X[Y <= Y.min() + tol]
            a, z = v.min(), v.max()
            if z - a < 0.025:
                continue
            val = round((a + z) * 500) * 1000
            if l + 15000 < val < h - 15000:
                # Favor widely separated modes, with a bonus for orbit cuts.
                m = len({g[t] for g in d.perms if all(b[i] == b[g[i]] for i in range(len(b)))})
                pool.append(((z - a) * p * (1 + 0.23 * (m - 1)), t, val))
    if not pool:
        for t in d.edges:
            l, h = b[t]
            if h - l > 35000:
                pool.append(((h - l) / 1.0e7, t, (l + h) // 2))
    return sorted(pool, reverse=True)


def original(j, i, key):
    d, b, y = problem(j, i)
    S, node = base[str(j)][i]
    for k in key:
        b = split(d, b, node[1], node[2])[int(k)]
        node = node[3 + int(k)]
    if not key and cached(j, i).exists():
        y = np.load(cached(j, i))
    else:
        y = restore(node[2])
    return d, b, y


def test(arg):
    j, i, key = arg
    d, b, y = original(j, i, key)
    t0 = time.process_time()
    y, v = fit.optimize(j, y, b, (0, 0, 440, 650, 255))
    A = spread(4)
    z = opts(d, b, A)[:4]
    print(j, i, key, float(v[0]), z, time.process_time() - t0, flush=True)
    for _, t, q in z[:1]:
        k = d.edges.index(t)
        print(j, i, key, t, A[k][A[k, :, 1] < 0.0002].round(6).tolist(), flush=True)
        for ii, c in enumerate(split(d, b, t, q)):
            x, r = fit.optimize(j, y, c, (0, 0, 370, 365, 130))
            sc = scalar.verify(d, c, pack(j, None, x), 7, 1.0e-6)[0]
            print(
                j,
                i,
                key,
                t,
                q,
                ii,
                float(r[0]),
                sc,
                opts(d, c, spread(4))[:2],
                time.process_time() - t0,
                flush=True,
            )


def pending():
    for path in place.glob("*/*"):
        j, i = map(int, path.parent.name.split("."))
        if (here / f"build/tree{j}-{i}/closed").exists():
            continue
        if (tree / f"prune/first/{j}.{i}.json").exists():
            continue
        v = json.loads(path.read_text())[1]
        if v < target:
            yield j, i, path.name[1:], v


def solve(args):
    j, i, key, old = args
    out = stage / f"{j}.{i}"
    out.mkdir(exist_ok=True, parents=True)
    file = out / ("p" + key)
    if file.exists():
        return
    d, b, y = original(j, i, key)
    visits = 0
    t0 = time.process_time()
    limit = int(os.getenv("NODES", 32))

    def visit(c, z, depth):
        nonlocal visits
        if not c:
            return 1.0, ["E"]
        visits += 1
        best = -1.0
        node = None

        def exact(z):
            v = pack(j, None, z)
            s, m = scalar.verify(d, c, v, 7, 1.0e-6)
            return s, ["Q", 7, 1.0e-6, v]

        for num, it in enumerate(
            ([(0, 0, 425, 570, 230)] if not depth else [(0, 0, 265, 215, 0)])
            + [(0, 0, 0, 550, 340)]
        ):
            z, r = fit.optimize(j, z, c, it)
            st = 4 if it[4] else 3
            if r[0] < target - 0.00085:
                break
            if r[0] < target + 0.00008:
                continue
            vec = fit.vector(z)
            if r[0] > target + 0.002:
                val = d.score(c, vec, 88) / (int(vec[991]) * 2**28)
                if val > target:
                    return val, ["L", 88, vec.tolist()]
            if num or r[0] > target + 0.0006:
                q, p = exact(z)
                if q > best:
                    best = q
                    node = p
                if best >= target:
                    return best, node
        choices = opts(d, c, spread(st))
        if not choices or visits >= limit or depth >= int(os.getenv("DEPTH", 10)):
            return (best, node) if node else exact(z)
        _, t, q = choices[0]
        l, r = split(d, c, t, q)
        v1, p = visit(l, z, depth + 1)
        v2, s = visit(r, z, depth + 1)
        if min(v1, v2) > best:
            return min(v1, v2), ["B", t, q, p, s]
        return best, node

    v, node = visit(b, y, 0)
    if v > old:
        file.write_text(json.dumps(["replace", v, node], separators=(",", ":")))
    else:
        file.write_text(json.dumps(["keep", old]))
    print(
        j,
        i,
        key or "-",
        round(old, 7),
        round(max(old, v), 7),
        visits,
        round(time.process_time() - t0, 2),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        if "test" in sys.argv:
            team.map(
                test,
                [
                    (8, 1, "111"),
                    (8, 8, "1"),
                    (7, 24, ""),
                    (3, 6, "00"),
                    (8, 4, "011"),
                    (8, 27, "1"),
                ],
                chunksize=1,
            )
        else:
            jobs = sorted(pending(), key=lambda x: x[3])
            print(len(jobs), "jobs", flush=True)
            team.map(solve, jobs, chunksize=1)
