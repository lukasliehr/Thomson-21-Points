from zoom import *
import zoom

dg = 945 + extra
NAMES = [(2, 1.7, 0.7), (3, 1.7, 0.7), (1, 1, 1), (4, 1, 1), (7, 0.8, 1.3), (10, 1.9, 0.75)]


def startlab():
    global lib
    prep()
    lib = loadlib(wd / "build" / os.getenv("ENGINE", "speed.so"))
    models.lib = lib
    for v in ["lift_setup", "metric_beta", "price"]:
        f = getattr(lib, v)
        q = getattr(trial.lib, v)
        f.argtypes = q.argtypes
        f.restype = q.restype
    lib.getspread.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int]
    lib.getspread.restype = None


def setupcost(j, i, k, b, X, y, tau, old=True, params=None):
    if old:
        y[dg : dg + 6] = [0.0047, 0.0047, 0.00025, 0.00024, 0.00025, 0.0002]
    prices = []
    settings = []
    for t, l, m in NAMES:
        a, p = argpack(j, i, b, X, t, 1000, l, m)
        prices.append(a)
        settings.append(p)
    q = np.ascontiguousarray(np.array(prices).transpose(1, 0, 2))
    lib.price(q.ctypes.data)
    models.config(j, tau, params or [13, 7, 3, 2], True)
    return settings


def cert(j, Y, tau, params, lev=10):
    rows = []
    for a, (_, dirs) in zip(Y[dg : dg + 6], params, strict=True):
        for x, y, r, costs in dirs:
            v = round(r * float(a))
            if v:
                rows.append([x, y, v, costs])
    return node(j, [params[0][0], rows], Y, tau, lev)


def spread(j, st):
    size = ([25, 49, 49, 97, 193] if os.getenv("ENGINE") == "dense.so" else [21, 41, 41, 81, 81])[
        st
    ]
    out = np.zeros((57, size, 2))
    lib.getspread(ct.create_string_buffer(rows[j]), out.ctypes.data, st)
    return out


def quick(j, b, y, st, n):
    t = [0] * 5
    t[st] = n
    Y, r = cost(lib, j, b, y, t)
    return Y, r, spread(j, st)


def sample(key):
    j, i, k = key
    d, b, sf = current(key, "")
    X, E = ref(j, i, b)
    y, tau, _, pr, par = loadroot(key, sf)
    settings = setupcost(j, i, k, b, X, y, tau)
    t0 = time.process_time()
    for st, n in [(3, 600), (4, 1240), (4, 1980), (4, 2030)]:
        y, r, rg = quick(j, b, y, st, n)
        a = cert(j, y, tau, settings)
        val = law.score(d, b, a)
        print(
            j,
            i,
            k,
            n,
            round(float(r), 7),
            round(float(val), 7),
            np.round(y[dg : dg + 6] * 1000, 3).tolist(),
            round(time.process_time() - t0, 2),
            flush=True,
        )
        if val > 0:
            (wd / f"build/q{j}.{i}.{k}").write_text(json.dumps(a, separators=(",", ":")))
            return
    np.savez(wd / f"build/z{j}.{i}.{k}", y=y, G=rg, t=tau)


if __name__ == "__main__":
    startlab()
    js = [(3, 77, 2), (8, 23, 20), (3, 77, 0), (8, 23, 24), (8, 23, 25), (3, 77, 3)]
    with mp.get_context("fork").Pool(6) as team:
        team.map(sample, js, chunksize=1)
