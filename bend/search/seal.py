from refine import *
import refine

j, i, path = 8, 72, "111111111011111111"


def run(key):
    t, amt, l, m = key
    dest = wd / "build/seal" / f"{j}.{i}.{path}.{t}.{amt}.{l}.{m}"
    d, b, _ = get(j, i, path)
    state = np.load(wd / "build/bolt" / f"{j}.{i}.{path}.7.5.5.1.7.0.65.npz")
    y, tau, rg = state["y"], state["t"], state["G"]
    X, E = ref(j, i, b)
    pr, params = argpack(j, i, b, X, t, amt, l, m)
    trial.lib.price(pr.ctypes.data)
    models.config(j, tau, [9, 5, 3, 2], True)
    obs = []
    best = -1
    t0 = time.process_time()
    for st, n in [(4, 740), (4, 1370), (4, 1850), (4, 2920)]:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        u = node(j, params, y, tau)
        val = float(law.score(d, b, u))
        print(
            *key,
            n,
            round(float(v), 7),
            round(val, 7),
            round(time.process_time() - t0, 1),
            flush=True,
        )
        if val > 0:
            dest.write_text(json.dumps(u, separators=(",", ":")))
            return
        if n > 1000 and val < -0.00045:
            return


if __name__ == "__main__":
    os.environ["NAME"] = "seal"
    prep()
    js = [
        (7, 5.5, 1.7, 0.65),
        (7, 6.6, 1.7, 0.65),
        (7, 5, 2.1, 0.5),
        (7, 5, 2, 0.8),
        (7, 6.2, 2, 0.65),
    ]
    with mp.get_context("fork").Pool(5) as team:
        team.map(run, js, chunksize=1)
