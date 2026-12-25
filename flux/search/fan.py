from fit_sum import *
import wheels
import core.tasks as ta


def one(job):
    (j, t, k, v), qs = job
    d = data[j][0]
    b = ta.hull(d, qs)
    if not b:
        print("empty", j, t, k, v)
        return
    p = wheels.price(j, t).astype("d") / 100
    fit.fit.condition(p.ctypes.data)
    y = problem(j, 0)[-1].copy()
    y[945] = 0.1
    out = dest / f"{j}.{t}.{k}.{v}"
    if out.exists():
        return
    s = -100
    for it in [(0, 370, 540, 250, 0), (0, 0, 490, 560, 270), (0, 0, 0, 600, 590)]:
        y, a = fit.optimize(j, y, b, it)
        u = fit.vector(y)
        w = int(u[945]) // 100
        u[945] = 0
        if w * 284 <= 2**24:
            for high in [False, True]:
                try:
                    s = wheels.charge(j, t, b, u, w, high) / (int(u[991]) * 2**28)
                except AssertionError:
                    s = -1000
                if s > 0:
                    break
        if s > 0:
            out.write_text(json.dumps(["H" if high else "L", w, u.tolist()], separators=(",", ":")))
            break
        if a[0] < -0.009:
            break
    print(j, t, k, v, len(qs), w, round(a[0], 6), round(s, 6), flush=True)


if __name__ == "__main__":
    prepare()
    for arg in sys.argv[1:]:
        rho = int(arg) if arg != "free" else None
        dest = here / "build" / ("fan" + arg)
        dest.mkdir(exist_ok=True)
        for level in [0, 1]:
            selector = (lambda j, u, k, i, e: i + 1) if level else None
            A = wheels.tasks(rho, selector)
            B = [
                (k, q)
                for k, q in sorted(A.items())
                if not (dest / f"{k[0]}.{k[1]}.{k[2]}.0").exists()
            ]
            print("size", arg, level, len(B), flush=True)
            with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
                team.map(one, B, chunksize=1)
