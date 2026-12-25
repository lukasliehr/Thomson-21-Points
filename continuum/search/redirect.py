"""Branch on cuts chosen from marginal differences on individual event boxes."""

from deep import *


def subbox(j, path):
    out = here / "build" / ("tree" + str(j))
    d, b, y = base(j)
    T = template(j)
    for k, i in enumerate(path):
        f = out / ("r" + path[:k])
        _, t, v = json.loads(f.read_text())
        b = split(d, b, t, v)[int(i)]
        y = np.load(str(f) + ".npy")
    return d, b, y, T


def side_trials(arg):
    j, path, t, v = arg
    d, b, y, T = subbox(j, path)
    st = time.process_time()
    val = []
    for c in split(d, b, t, v):
        if not c:
            val.append(9.0)
            continue
        z, r = fit.optimize(j, y, c, (0, 0, 550, 340, 0))
        val.append(r[0])
    return j, path, t, v, T[t], *val


def jobs(j, path):
    d, b, y, T = subbox(j, path)
    for t in d.edges:
        l, h = b[t]
        if (l >= 440000 and T[t] < 0.68) or h <= 510000:
            v = int((min(max(T[t] * 1e6, l + 45000), h - 45000) + 5000) // 10000) * 10000
            if h <= 510000:
                v = 395000 if h <= 440000 else 450000
            if v < l + 15000 or v > h - 15000:
                continue
            yield j, path, t, v


if __name__ == "__main__":
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 3))) as team:
        for j, path, t, v, c, u, w in team.imap_unordered(
            side_trials,
            sum([list(jobs(int(x.split(":")[0]), x.split(":")[1])) for x in sys.argv[1:]], []),
        ):
            print(j, path, t, v, round(c, 4), round(u, 6), round(w, 6), flush=True)
