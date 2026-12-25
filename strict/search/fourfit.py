from rad import *
import rad
from strict import four


def one(item):
    j, s, b, n = item
    d = data[j][0]
    dest = home / "build/four" / (".".join(map(str, (j, *s))))
    p = four.polynomial(s)
    r = p.astype("d") / 6000
    rad.lib.condition(r.ctypes.data)
    z = problem(j, 0)[-1].copy()
    z[945] = 0.04
    for it in [(0, 0, 490, 540, 150), (0, 0, 0, 570, 630)]:
        z, a = cost(rad.lib, j, b, z, it)
        u = fit.vector(z).tolist()
        w = int(u[945]) // 6000
        u[945] = 0
        h = four.compare(d, b, u, w, p)
        if h > 0:
            dest.write_text(json.dumps([w, u]))
            break
        if a < -0.004:
            break
    print(j, *s, n, round(a, 7), round(h / (2**28 * u[991]), 7), w, flush=True)


if __name__ == "__main__":
    init()
    (home / "build/four").mkdir(exist_ok=True)
    jobs = list(four.groups())
    print(len(jobs))
    with mp.get_context("fork").Pool(5) as team:
        team.map(one, jobs, chunksize=1)
