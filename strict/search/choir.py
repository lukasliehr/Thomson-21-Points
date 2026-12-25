from stars import *


def one(job):
    j, i, t, k, h, b = job
    d = data[j][0]
    f = home / "build/shape" / f"{j}.{i}.{t}.{k}.{h}"
    if f.exists():
        return
    y = np.load(tree / "flux/build/return" / f"{j}.{i}" / ("r" + k[:-1] + ".npy"))
    n = 0

    def visit(b, x, depth):
        nonlocal n
        if not b:
            return ["E"]
        if n >= 32:
            return
        n += 1
        for z, it in enumerate([(0, 0, 320, 350, 90), (0, 0, 0, 520, 380)]):
            x, r = fit.optimize(j, x, b, it)
            if r[0] < -0.0013:
                break
            if r[0] < 0.00017:
                continue
            u = fit.vector(x)
            if d.score(b, u, 88) > 0:
                return ["L", 88, u.tolist()]
            if z > 0:
                w = pack(j, None, x)
                v = scalar.verify(d, b, w, 8, 7e-7)[0]
                if v > 0:
                    return ["Q", 8, 7e-7, w]
        opts = balance.opts(d, b, balance.spread(4))
        if not opts:
            return
        _, a, c = opts[0]
        a, c = int(a), int(c)
        L = visit(d.child(b, a, 1, c), x, depth + 1)
        if L:
            R = visit(d.child(b, a, 0, c), x, depth + 1)
            if R:
                return ["B", a, c, L, R]

    node = visit(b, y, 0)
    if node:
        f.write_text(json.dumps(node, separators=(",", ":")))
    print(j, i, t, k, bool(node), n, flush=True)


if __name__ == "__main__":
    js = []
    for i in [71, 72]:
        d = data[8][0]
        p = st.ta.rec[8, i]["to_record"]
        U = {slot(p[x], p[y]) for x, y in st.ta.chart["edges"]}
        v = slot(p[0], p[15])
        keys = json.loads((home / f"build/{i}.deep").read_text())
        for k in keys:
            d, b, q = get(8, i, k)
            if b[v][0] >= 501000:
                continue
            for t in U - {v}:
                b[t][0] = max(b[t][0], 501000)
            js.append((8, i, v, k, 501000, d.child(b, v, 1, 501000)))
    balance.setup()
    print("jobs", len(js))
    with mp.get_context("fork").Pool(5) as team:
        team.map(one, js, chunksize=1)
