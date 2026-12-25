from lab import *
import rad, diagonals as dg


def root(key):
    j, i, code, h = key
    return wd / "build/diag" / f"{j}.{i}.{code}.{h}"


def test(j, i, c, y, q, N, allow):
    d = data[j][0]
    z = y.copy()
    amp = max(
        1.0,
        np.max(np.abs(z[:525])) ** 2,
        np.max(np.abs(z[525:])),
        (z[:525].reshape(-1, 21) ** 2).sum(0).max() / 6,
        3 * abs(z[945]),
    )
    z[:525] /= np.sqrt(amp)
    z[525:] /= amp
    u = np.rint(z * (1 << 24)).astype("i4").tolist()
    w = max(1, round(u[945] / N))
    u[945] = 0
    a = np.array(q * w, "i4")
    assert max(abs(a)) <= 2**24
    for high in [False, True] if allow else [False]:
        (dg.kernel.fine if high else dg.kernel.lib).price(a.ctypes.data)
        val = d.score(c, np.array(u, "i4"), 87, high) / (u[991] * 2**28)
        if val > 0 or val < -0.0025:
            break
    return val, ["H" if high else "L", w, u]


def task(arg):
    j, i, m, h = arg
    path = root(arg)
    path.mkdir(exist_ok=True, parents=True)
    if (path / "r").exists():
        return
    d, b, y = get(j, i)
    b = dg.restrict(j, i, b, m, h)
    if not b:
        (path / "r").write_text('["E"]')
        return
    p, N = dg.coeffs(j, i, m, h)
    cond = p.astype("d") / N
    rad.lib.condition(cond.ctypes.data)
    y = np.load(wd / "build/lone" / f"{j}.{i}.npy")
    y[945] = 0.1
    y, v = cost(rad.lib, j, b, y, [0, 0, 320, 460, 100])
    a, n = test(j, i, b, y, p, N, True)
    if a > 0:
        (path / "r").write_text(json.dumps(n, separators=(",", ":")))
    else:
        np.save(path / "init.npy", y)
    print(*arg, round(v, 5), round(a, 6), round(y[945], 5), flush=True)


if __name__ == "__main__":
    rad.init()
    jobs = [
        (j, i, m, h)
        for m, h in [("sum", 955), ("sq", 358), ("gap", 70)]
        for j, i in dg.singlekeys()
        if (j, i) not in [(3, 4), (7, 2)]
    ]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(task, jobs, chunksize=1)
