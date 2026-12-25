from focus import *


def job(args):
    j, i, key, sel = args
    t = time.process_time()
    out = here / f"build/tree{j}-{i}"
    d, b, y, seq = sub(j, i, key)
    T = template(j)
    tau = T[d.edges]
    sy = out / ("m" + key + ".npy")
    if not sy.exists():
        sy = out / ("m" + key[:-1] + ".npy")
    if sel == 0 and sy.exists():
        y = np.load(sy)
    else:
        y = start(y)
    config(j, tau, [(16, 9, 3, 7), (30, 14, 9, 24)][sel], True)
    for it in [(0, 0, 0, 1280, 270), (0, 0, 0, 0, 850), (0, 0, 0, 0, 1400)]:
        y, r = warm(j, y, b, it)
        v = pack(j, tau, y)
        sc, m = scalar.verify(d, b, v, 9, 1.0e-7)
        print(j, i, key, sel, r[0], sc, round(time.process_time() - t, 2), flush=True)
        if sc > 0:
            f = out / ("a" + key + "-" + str(sel))
            f.write_text(json.dumps(["Q", 9, 1.0e-7, v], separators=(",", ":")))
            break
        np.save(out / ("u" + key + "-" + str(sel)), y)


if __name__ == "__main__":
    init()
    scalar.init()
    keys = holes(8, 91)
    with mp.get_context("fork").Pool(3) as team:
        team.map(job, [(8, 91, k, s) for s in (0, 1) for k in keys])
