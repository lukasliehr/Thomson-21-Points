from grow import *


def existing(j):
    d = Domain(j)
    b = d.root
    path = here / "build" / f"cuts{j}"
    steps = json.loads(path.read_text()) if path.exists() else []
    for t, k, v, x, z in steps:
        if t < 0:
            return None
        b = d.child(b, t, 1 - k, v, True)
    return d, b, steps


def bench(j):
    r = existing(j)
    if r is None:
        return
    d, b, steps = r
    cen = template(j)
    q = sorted([t for t in d.edges if cen[t] < 0.5], key=lambda t: cen[t])
    y = np.load(here / f"build/seed{j}.npy")
    y, s = fit.optimize(j, y, b, (0, 500, 700, 400, 0))
    print(j, "root", q, s[0], flush=True)
    for k, v, all in [
        (1, 440000, False),
        (0, 440000, False),
        (0, 500000, False),
        (1, 500000, False),
        (1, 440000, True),
        (1, 480000, True),
        (0, 440000, True),
    ]:
        c = [x.copy() for x in b]
        for t in q if all else q[:1]:
            c[t][k] = v
        assert d.refine(c)
        u, r = fit.optimize(j, y, c, (0, 520, 720, 400, 0))
        v1 = d.score(c, fit.vector(u)) / 2**52
        print(j, k, v, all, round(r[0], 6), round(v1, 6), flush=True)


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    with mp.get_context("fork").Pool(3) as team:
        team.map(bench, list(map(int, sys.argv[1:])))
