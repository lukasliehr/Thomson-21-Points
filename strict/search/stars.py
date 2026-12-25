from highrun import *


def roots(j, i, depth):
    ks = sorted(set(k[:depth] for k in need(j, i)))
    d = data[j][0]
    boxes = [get(j, i, k)[1] for k in ks]
    return ks, st.ta.hull(d, [(b,) for b in boxes])


def shapes(j, i, bound, h):
    d = data[j][0]
    r = st.ta.rec[j, i]
    p = r["to_record"]
    Y = set(map(tuple, st.ta.chart["edges"]))
    for e in sorted(Y):
        u = slot(p[e[0]], p[e[1]])
        m = bound[u][0]
        if m < h:
            yield u, d.child(bound, u, 1, h)


def trial(arg):
    j, i, t, k, h, b = arg
    g = data[j][0]
    dest = home / "build/shape"
    f = dest / f"{j}.{i}.{t}.{k}.{h}"
    if f.exists():
        return
    if not b:
        f.write_text('["E"]')
        return
    z = problem(j, i)[-1]
    if k != "C":
        z = np.load(tree / "flux/build/return" / f"{j}.{i}" / ("r" + k[:-1] + ".npy"))
    obs = []
    for it in [(0, 0, 410, 510, 150), (0, 0, 0, 570, 430)]:
        z, a = fit.optimize(j, z, b, it)
        u = fit.vector(z)
        v = g.score(b, u, 88) / (int(u[991]) * 2**28)
        obs.append(round(v, 6))
        if v > 0:
            f.write_text(json.dumps(["L", 88, u.tolist()], separators=(",", ":")))
            break
        if a[0] < -0.001:
            break
        if a[0] > 0:
            y = pack(j, None, z)
            s = scalar.verify(g, b, y, 8, 7e-7)[0]
            if s > 0:
                f.write_text(json.dumps(["Q", 8, 7e-7, y], separators=(",", ":")))
                break
    print(i, t, k, h, int(f.exists()), obs, flush=True)


if __name__ == "__main__":
    (home / "build/shape").mkdir(exist_ok=True)
    js = []
    for i in [71, 72]:
        k, b = roots(8, i, 9)
        print(i, k)
        (home / f"build/{i}.keys").write_text(json.dumps(k))
        for t, c in shapes(8, i, b, 501000):
            js.append((8, i, t, "C", 501000, c))
    balance.setup()
    with mp.get_context("fork").Pool(5) as team:
        team.map(trial, js, chunksize=1)
