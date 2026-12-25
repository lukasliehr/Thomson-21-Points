from base import *

sys.path.insert(0, str(home))
import radial


def init():
    global lib
    radial.init()
    lib = loadlib(home / "build/penalty.so")
    lib.condition.argtypes = [ct.c_void_p]
    lib.condition.restype = None
    lib.getspread.argtypes = [ct.c_void_p, ct.c_int]
    lib.getspread.restype = None


def array(j, i, rho):
    t = np.array(radial.centers(j, i), "d") / 1e12
    return np.r_[2 * t, np.full(210, -2 / 3), rho / 1000 - 70 - t @ t]


def extract(j, i, rho, b, z, allow=True):
    # The kernel restricts the added constant to a single unit in magnitude.
    z = z.copy()
    amp = max(
        1.0,
        np.max(np.abs(z[:525])) ** 2,
        np.max(np.abs(z[525:])),
        (z[:525].reshape(-1, 21) ** 2).sum(0).max() / 6,
        155 * abs(z[945]),
    )
    z[:525] /= np.sqrt(amp)
    z[525:] /= amp
    u = np.rint(z * (1 << 24)).astype("i4").tolist()
    w = u[945]
    u[945] = 0
    if w < 1:
        return -1, None
    for tag in ["L", "H"] if allow else ["L"]:
        v = radial.check(j, i, b, u, tag, 87, w, rho)
        a = v / (w * 2**28)
        if a > 0 or a < -0.5:
            return a, [tag, 87, w, rho, u]
    return a, [tag, 87, w, rho, u]


def one(inp):
    j, i, rho = inp
    d, b, x = get(j, i)
    p = array(j, i, rho)
    lib.condition(p.ctypes.data)
    x[945] = 0.011
    z, s = cost(lib, j, b, x, [0, 0, 490, 630, 120])
    h, t = extract(j, i, rho, b, z)
    np.save(home / "build/radius" / f"{j}.{i}.{rho}", z)
    if h > 0:
        (home / "build/radius" / f"{j}.{i}.{rho}.json").write_text(
            json.dumps(t, separators=(",", ":"))
        )
    print(
        " ".join(map(str, [j, i, rho, round(s, 6), round(z[945], 7), round(rho / 1000 - h, 6)])),
        flush=True,
    )


if __name__ == "__main__":
    (home / "build/radius").mkdir(exist_ok=True)
    init()
    jobs = [(j, i, int(m)) for j, i in radial.keys for m in sys.argv[1:]]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(one, jobs, chunksize=1)
