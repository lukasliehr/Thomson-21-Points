from zoom import *


def trybox(item):
    key, path = item
    j, i, k = key
    d, b, f = current(key, path)
    if not b:
        return
    dest = wd / "build/screen" / f"{j}.{i}.{k}.{path}"
    if dest.exists():
        return True
    # Use the earlier signed witness as an initialization.
    z = sol[k][:1391] / 2**34
    v = -1
    t0 = time.process_time()
    for m, it in enumerate([(0, 0, 290, 380, 0), (0, 0, 0, 495, 180), (0, 0, 0, 0, 720)]):
        z, a = fit.optimize(j, z, b, it)
        if a[0] < -0.0013:
            break
        if a[0] < 0.0001:
            continue
        u = fit.vector(z)
        if a[0] > 0.002 and d.score(b, u, 88) > 0:
            dest.write_text(json.dumps(["L", 88, u.tolist()], separators=(",", ":")))
            v = 0
            break
        if m or a[0] > 0.0006:
            w = pack(j, None, z)
            v = scalar.verify(d, b, w, 8, 7e-7)[0]
            if v > 0:
                dest.write_text(json.dumps(["Q", 8, 7e-7, w], separators=(",", ":")))
                break
    print(
        j,
        i,
        k,
        path,
        int(dest.exists()),
        round(float(a[0]), 6),
        round(v, 6),
        round(time.process_time() - t0, 2),
        flush=True,
    )
    return dest.exists()


def oldlaunch():
    global sol
    sol = np.array(json.loads(lzma.decompress((repo / "crown59/six.xz").read_bytes())), dtype="d")
    balance.setup()
    (wd / "build/screen").mkdir(exist_ok=True)


def targets(n):
    js = set()
    for k in sorted(polar.roots):
        if k[0] != 3:
            continue
        for key, p in leaves(k):
            js.add((key, p[:n]))
    return sorted(js)


if __name__ == "__main__":
    oldlaunch()
    js = targets(int(sys.argv[1]))
    print("initial", len(js))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        scores = team.map(trybox, js, chunksize=1)
    print("pass", sum(bool(v) for v in scores))
