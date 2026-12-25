from rad import *
import rad


def split(j, i, b, z, st):
    d = data[j][0]
    K = balance.spread(st)
    # Choose the widest disagreement on the oriented two-face envelopes.
    options = balance.opts(d, b, K)
    if not options:
        return None
    _, u, k = options[0]
    return int(u), int(k)


def one(args):
    j, i, R = args
    d, b, x = get(j, i)
    path = home / "build/radius" / f"{j}.{i}.{R}"
    dst = path.with_name(path.name + ".json")
    if dst.exists():
        return
    if (
        int(os.getenv("SKIP", 0))
        and (home / "build/radius" / f"{j}.{i}.{int(os.getenv('SKIP'))}.json").exists()
    ):
        return
    start = time.process_time()
    if Path(str(path) + ".npy").exists():
        x = np.load(str(path) + ".npy")
    else:
        x[945] = 0.011
        if int(os.getenv("WARM", "0")):
            pth = home / "build/radius" / f"{j}.{i}.{int(os.getenv('WARM'))}.npy"
            if pth.exists():
                x = np.load(pth)
    u = array(j, i, R)
    rad.lib.condition(u.ctypes.data)
    count = 0
    limit = int(os.getenv("CAP", 65))

    def visit(c, z, lvl):
        nonlocal count
        if not c:
            return ["E"]
        if count >= limit:
            return
        count += 1
        for m, it in enumerate(
            ([(0, 0, 490, 710, 190)] if not lvl else [(0, 0, 230, 320, 0)])
            + [(0, 0, 0, 500, 450), (0, 0, 0, 0, 920)]
        ):
            z, v = cost(rad.lib, j, c, z, it)
            st = 4 if it[4] else 3
            if v < -0.0015:
                break
            if v > 0.00012:
                s, node = extract(j, i, R, c, z, v < 0.004)
                if s > 0:
                    return node
        if lvl > 16:
            return
        cut = split(j, i, c, z, st)
        if cut is None:
            return
        t, q = cut
        ll = visit(d.child(c, t, 1, q), z, lvl + 1)
        if ll:
            rr = visit(d.child(c, t, 0, q), z, lvl + 1)
            if rr:
                return ["B", t, q, ll, rr]

    node = visit(b, x, 0)
    if node:
        dst.write_text(json.dumps(node, separators=(",", ":")))
    print(j, i, R, count, int(node is not None), round(time.process_time() - start, 1), flush=True)


if __name__ == "__main__":
    init()
    jobs = [(j, i, int(m)) for j, i in radial.keys for m in sys.argv[1:]]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(one, jobs, chunksize=1)
