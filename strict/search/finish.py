from highrun import *


def splitpath(arg):
    j, i, path = arg
    d, b, x = get(j, i, path)
    if not b:
        save(j, i, path, ["E"])
        return True
    sf = None
    for n in range(len(path), 0, -1):
        f = Path(str(name(j, i, path[:n])) + ".state.npz")
        if f.exists():
            sf = np.load(f)
            break
    if not sf:
        return task(arg)
    tt = time.process_time()
    y, tau, rg = sf["y"], sf["t"], sf["G"]
    models.config(j, tau, [16, 9, 3, 7], True)
    out = []
    w = lifted(j, y, tau)
    v, _ = high.score(d, b, w, 9, 2e-7)
    out.append(v)
    if v > 0:
        save(j, i, path, ["P", 9, 2e-7, w])
    else:
        # First try to release just enough constraint with the parent.
        best = v
        yy, gg = y, rg
        for st, c in [(3, 210), (4, 360), (4, 615)]:
            y, r, rg = remesh.refine(j, b, y, rg, st, c)
            if r < -0.0002 and st == 3:
                continue
            s = rational(j, i, b, y, tau, path, 10, 1.3e-7)
            out.extend([r, s])
            if s > 0:
                break
            if s > best:
                yy, gg = y, rg
                best = s
        if not name(j, i, path).exists():
            np.savez(str(name(j, i, path)) + ".state", y=yy, G=gg, t=tau)
    report(j, i, path, out, tt)
    return name(j, i, path).exists()


if __name__ == "__main__":
    setup()
    j, i = map(int, sys.argv[1].split("."))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        for n in map(int, sys.argv[2:]):
            js = jobs(j, i, n)
            print("Paths", n, len(js), flush=True)
            rep = team.map(splitpath, js, chunksize=1)
            print("Success", sum(rep), "of", len(js), "remaining", len(need(j, i)), flush=True)
