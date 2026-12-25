from highfit import *
import highfit, models


def setup():
    global fitx
    highfit.setup()
    fitx = loadlib(home / "build/lifted.so")
    models.lib = fitx
    fitx.getspread.argtypes = [ct.c_void_p, ct.c_int]
    fitx.getspread.restype = None
    fitx.pickaxes.argtypes = [ct.c_void_p, ct.c_int]
    fitx.pickaxes.restype = None
    fitx.lift_setup.argtypes = [ct.c_void_p] * 3 + [ct.c_int]
    fitx.lift_setup.restype = None
    fitx.metric_beta.argtypes = [ct.c_void_p] * 2
    fitx.metric_beta.restype = ct.c_double
    remesh.mesh = fitx


def lifted(j, y, tau):
    v = pack(j, None, np.r_[np.zeros(525), y[525 + extra : 1391 + extra]])
    vals = np.rint(y[: 525 + extra] * 2**34).astype("i8").tolist() + v[525:]
    # Reuse the dyadic conversion with the longer harmonic prefix.
    import probe

    before = probe.beta
    try:
        probe.beta = lambda _, u: models.beta(j, y)
        temp = probe.pack(j, tau, np.r_[np.zeros(1391), y[1391 + extra :]])
    finally:
        probe.beta = before
    return vals + temp[1391:]


def runfit(j, b, z, tau, steps=None, params=(16, 9, 3, 7)):
    d = data[j][0]
    v = extend(z)
    v, r = cost(highfit.hsp, j, b, v, [0, 0, 0, 550, 180])
    G = remesh.regime(highfit.hsp, 4, 41)
    models.config(j, tau, params, True)
    y = np.r_[v, models.start(z)[1391:]]
    if steps is None:
        steps = [(2, 450), (3, 780), (4, 1130), (4, 1630)]
    for st, count in steps:
        y, r, G = remesh.refine(j, b, y, G, st, count)
        yield y, r, G


def sample(item):
    j, i, path = item
    d, b, x = get(j, i, path)
    t0 = time.process_time()
    z, a = cost(highfit.old, j, b, x, [0, 0, 210, 310, 0])
    t = template(j)[d.edges]
    out = []
    for y, c, G in runfit(j, b, z, t):
        w = lifted(j, y, t)
        s, report = high.score(d, b, w, 8, 7e-7)
        out.extend([c, s])
        if s > 0:
            (home / "build" / ("lift%d.%d.%s" % item)).write_text(
                json.dumps(["P", 8, 7e-7, w], separators=(",", ":"))
            )
            break
    print(
        " ".join(
            map(
                str,
                [j, i, path or "-"]
                + [round(p, 6) for p in out]
                + [round(time.process_time() - t0, 3)],
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    js = [
        (3, 155, "1" * 25),
        (3, 155, "1" * 19),
        (8, 70, "1" * 14),
        (8, 70, "1" * 18),
        (8, 0, ""),
        (3, 0, ""),
        (8, 71, "1" * 12),
        (3, 77, "1" * 10),
        (8, 23, "1" * 10),
    ]
    with mp.get_context("fork").Pool(5) as team:
        team.map(sample, js, chunksize=1)
