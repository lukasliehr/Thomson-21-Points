"""Reprice individual weak comparisons in a previously replayed signed archive."""

from balance import *
import assemble


def planning():
    jobs = []
    active = set(assemble.sources(False))
    for j, i, S, record, h, node in assemble.items(here / "preview.xz"):
        if (j, i) in active or not holes(j, i):
            continue
        d, b, y = problem(j, i)

        def walk(t, r, c, key):
            if t[0] == "B":
                assert t[:3] == r[:3]
                for k, s in enumerate(split(d, c, t[1], t[2])):
                    walk(t[3 + k], r[3 + k], s, key + str(k))
                return
            if t[0] == "E":
                return
            worst = min(
                v for (a, e, k), v in costs.items() if j == a and e == i and k.startswith(key)
            )
            for name in ["more", "balance"]:
                f = here / "build" / name / f"{j}.{i}" / ("p" + key)
                if f.exists():
                    worst = max(worst, json.loads(f.read_text())[1])
            if worst < target:
                jobs.append((j, i, key, worst, r, c))

        walk(base[str(j)][i][1], node, b, "")
    return sorted(jobs, key=lambda p: p[3])


def repair(args):
    j, i, key, old, r, b = args
    out = stage / f"{j}.{i}"
    out.mkdir(exist_ok=True, parents=True)
    file = out / ("p" + key)
    if file.exists():
        return
    f = here / f"build/more/{j}.{i}/p{key}"
    if f.exists() and json.loads(f.read_text())[1] >= target:
        return
    t0 = time.process_time()
    d = data[j][0]
    count = 0
    limit = int(os.getenv("NODES", 35))

    def visit(c, z, depth, prior=None):
        nonlocal count
        if not c:
            return 1.0, ["E"]
        count += 1
        val, node = prior if prior else (-10.0, None)
        for ii, it in enumerate(
            ([(0, 0, 0, 460, 340)] if not depth else [(0, 0, 265, 215, 0)]) + [(0, 0, 0, 450, 460)]
        ):
            z, a = fit.optimize(j, z, c, it)
            st = 4 if it[4] else 3
            if a[0] < target - 0.0008:
                break
            if a[0] < target + 0.00008:
                continue
            if a[0] > target + 0.002:
                x = fit.vector(z)
                sc = d.score(c, x, 90) / (int(x[991]) * 2**28)
                if sc > target:
                    return sc, ["L", 90, x.tolist()]
            if ii or a[0] > target + 0.00061:
                v = pack(j, None, z)
                sc = scalar.verify(d, c, v, 7, 1.0e-6)[0]
                if sc > val:
                    val = sc
                    node = ["Q", 7, 1.0e-6, v]
                if val >= target:
                    return val, node
        ch = opts(d, c, spread(st))
        if not ch or count >= limit or depth >= 9:
            if node:
                return val, node
            v = pack(j, None, z)
            sc = scalar.verify(d, c, v, 7, 1.0e-6)[0]
            return sc, ["Q", 7, 1.0e-6, v]
        _, t, q = ch[0]
        l, r = split(d, c, t, q)
        v1, p = visit(l, z, depth + 1)
        v2, s = visit(r, z, depth + 1)
        if min(v1, v2) > val:
            return min(v1, v2), ["B", t, q, p, s]
        return val, node

    def rebuild(c, t, k):
        if t[0] == "B":
            l, u = split(d, c, t[1], t[2])
            p, q = rebuild(l, t[3], k + "0")
            v, w = rebuild(u, t[4], k + "1")
            return min(p, v), t[:3] + [q, w]
        if t[0] == "E":
            return 1.0, t
        prev = costs[j, i, k]
        if prev >= target or count >= limit:
            return prev, t
        z = np.array(t[-1][:1391]) / 2**34 if t[0] == "Q" else restore(t[-1])
        return visit(c, z, 0, (prev, t))

    v, node = rebuild(b, r, key)
    if v > old:
        file.write_text(json.dumps(["replace", v, node], separators=(",", ":")))
    else:
        file.write_text(json.dumps(["keep", old]))
    print(
        j,
        i,
        key or "-",
        round(old, 7),
        round(max(old, v), 7),
        count,
        round(time.process_time() - t0, 2),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    costs = {(j, i, k): v for j, i, k, v in json.loads((here / "build/preview.json").read_text())}
    jobs = planning()
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(repair, jobs, chunksize=1)
