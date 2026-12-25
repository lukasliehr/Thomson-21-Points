from solve import *

sys.path.insert(0, str(here))
import sums


def prepare():
    sums.init()
    os.environ["FITTER"] = str(here / "build/pressure.so")
    fit.setup()
    fit.fit.condition.argtypes = [ct.c_void_p]
    fit.fit.condition.restype = None


def one(args):
    j, sig, q, m = args
    b = sums.gather(j, q)
    p = sums.price(sig, m).astype("d") / 1000
    fit.fit.condition(p.ctypes.data)
    y = problem(j, 0)[-1].copy()
    y[945] = 0.15
    for it in [(0, 380, 550, 230, 0), (0, 0, 500, 680, 260), (0, 0, 0, 600, 600)]:
        y, a = fit.optimize(j, y, b, it)
        u = fit.vector(y)
        w = int(u[945]) // 1000
        u[945] = 0
        if w * m > 2**24:
            print("large", w, m)
            continue
        try:
            v = sums.test(j, b, sig, m, u, 85, w, False) / (int(u[991]) * 2**28)
            if v <= 0 and a[0] > 0:
                v = sums.test(j, b, sig, m, u, 85, w, True) / (int(u[991]) * 2**28)
        except AssertionError:
            v = -1000
        print(j, sig, len(q), m, w, round(a[0], 6), round(v, 6), flush=True)
        if v > 0:
            dst = here / "build" / ("sum-%d-%d-%d-%d-%d.json" % (j, *sig, m))
            dst.write_text(json.dumps([w, u.tolist()], separators=(",", ":")))
            return
        if a[0] < -0.013:
            break


if __name__ == "__main__":
    prepare()
    jobs = [
        (j, sig, q, int(m))
        for j in [3, 7, 8]
        for sig, q in sums.cover(j).items()
        for m in sys.argv[1:]
    ]
    with mp.get_context("fork").Pool(6) as team:
        team.map(one, jobs, chunksize=1)
