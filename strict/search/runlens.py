from lens import *
from live import leaves


def chosen(item):
    j, i, path = item
    d, b, x = get(j, i, path)
    f = home / "build" / ("live%d.%d.%s" % item)
    if f.exists():
        return True
    t0 = time.process_time()
    z, a = cost(highfit.old, j, b, x, [0, 0, 180, 510, 260])
    out = []
    for k, (st, c) in enumerate([(3, 480), (4, 820), (4, 1440), (4, 2470)]):
        if k == 0:
            t = center(j, i, b)[0]
            v = extend(z)
            v, r = cost(highfit.hsp, j, b, v, [0, 0, 0, 490, 450])
            G = remesh.regime(highfit.hsp, 4, 41)
            models.config(j, t, [18, 8, 2, 4], True)
            y = np.r_[v, models.start(z)[1391:]]
        y, r, G = remesh.refine(j, b, y, G, st, c)
        if r < -0.0002 and k < 2:
            continue
        w = lifted(j, y, t)
        s, report = high.score(d, b, w, 9, 3e-7)
        out.extend([r, s])
        if s > 0:
            f.write_text(json.dumps(["P", 9, 3e-7, w], separators=(",", ":")))
            break
        if k >= 2 and s < -0.0025:
            break
    if not f.exists():
        np.savez(str(f) + ".state", y=y, G=G, t=t)
    print(
        " ".join(
            map(
                str,
                [j, i, path, int(f.exists())]
                + [round(p, 7) for p in out]
                + [round(time.process_time() - t0, 3)],
            )
        ),
        flush=True,
    )
    return f.exists()


if __name__ == "__main__":
    setup()
    js = []
    for arg in sys.argv[1:]:
        j, i, n = map(int, arg.split("."))
        js += leaves(j, i, n)
    print("Paths", len(js), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        rep = team.map(chosen, js, chunksize=1)
    print("Success", sum(rep), "of", len(js))
