from base import *

sys.path.insert(0, str(home))
import high, remesh
from layout import extra, ranks, offsets

ids = np.concatenate([np.arange(z) + k for z, k in zip([9, 3, 4, 3, 2, 4], offsets)])


def extend(y):
    g = np.random.default_rng(42)
    a = 1e-4 * g.standard_normal((sum(ranks), 21))
    a[ids] = y[:525].reshape(-1, 21)
    return np.r_[a.ravel(), y[525:]]


def dyad(j, y):
    head = y[: 525 + extra]
    tail = pack(j, None, np.r_[np.zeros(525), y[525 + extra :]])[525:]
    return np.rint(head * 2**34).astype("i8").tolist() + tail


def setup():
    global old, hsp
    old = loadlib(tree / "coupled/build/spread.so")
    hsp = loadlib(home / "build/hspread.so")
    hsp.getspread.argtypes = [ct.c_void_p, ct.c_int]
    hsp.getspread.restype = None
    hmesh = loadlib(home / "build/hmesh.so")
    hmesh.getspread.argtypes = [ct.c_void_p, ct.c_int]
    hmesh.getspread.restype = None
    hmesh.pickaxes.argtypes = [ct.c_void_p, ct.c_int]
    hmesh.pickaxes.restype = None
    remesh.mesh = hmesh
    high.init()
    scalar.init()


def refine(j, b, z):
    d = data[j][0]
    v = extend(z)
    v, r = cost(hsp, j, b, v, [0, 0, 0, 640, 550])
    G = remesh.regime(hsp, 4, 41)
    yield v, r
    for st, count in [(2, 470), (3, 770), (4, 980), (4, 1440)]:
        v, r, G = remesh.refine(j, b, v, G, st, count)
        yield v, r


def test(item):
    j, i, path = item
    d, b, x = get(j, i, path)
    t0 = time.process_time()
    z, a = cost(old, j, b, x, [0, 0, 240, 480, 220])
    results = [remesh.actual(d, b, z)]
    for v, r in refine(j, b, z):
        w = dyad(j, v)
        s, report = high.score(d, b, w, 8, 7e-7)
        results.append(s)
        if s > 0:
            (home / "build" / ("high%d.%d.%s" % item)).write_text(
                json.dumps(["P", 8, 7e-7, w], separators=(",", ":"))
            )
            break
    print(
        " ".join(
            map(
                str,
                [j, i, path or "-"]
                + [round(p, 6) for p in results]
                + [round(time.process_time() - t0, 3)],
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    js = testset()
    js.insert(0, (3, 155, "1" * 25))
    js.insert(0, (3, 155, "1" * 22))
    with mp.get_context("fork").Pool(5) as team:
        team.map(test, js, chunksize=1)
