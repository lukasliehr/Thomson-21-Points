"""A progressive minimax construction on the previous signed leaves."""

from floorfit import *
from anchor import center
import kernel, scalar

floor = float(os.getenv("GOAL", "-.01650"))
place = here / "build/progress"


def collect():
    records = json.load(open(tree / "continuum/energy.json"))
    precalc = {(j, i, k): v for j, i, k, v in json.load(open(here / "openleaves.json"))}
    for j in data:
        for i, (S, t) in enumerate(base[str(j)]):
            if (here / f"build/tree{j}-{i}/closed").exists():
                continue
            if len(S) > 3:
                continue
            lo = float(records[str(j)][i]) - 167.6416224
            if lo >= floor:
                continue
            d, b, _ = problem(j, i)

            def walk(box, v, path):
                if v[0] != "B":
                    old = precalc.get((j, i, path), lo)
                    oldfile = dest / f"{j}.{i}" / ("p" + path)
                    if oldfile.exists():
                        old = json.loads(oldfile.read_text())[1]
                    if old < floor and v[0] != "E":
                        yield j, i, path, old, box, v
                else:
                    for m, c in enumerate(split(d, box, v[1], v[2])):
                        yield from walk(c, v[3 + m], path + str(m))

            yield from walk(b, t, "")


def solve(arg):
    j, i, key, old, c, parent = arg
    path = place / f"{j}.{i}"
    path.mkdir(exist_ok=True, parents=True)
    file = path / ("p" + key)
    if file.exists():
        return
    t0 = time.process_time()
    d = data[j][0]
    _, cap, v = parent
    yy = restore(v)
    score = d.score(c, np.array(v, "i4"), cap, parent[0] == "H") / (v[991] * 2**28)
    if score >= floor:
        file.write_text(json.dumps(["keep", score]))
        return
    T = templates[j].copy()
    new, h = center(j, i, c)
    T[d.edges] = new
    count = 0
    limit = int(os.getenv("NODES", 18))

    def visit(b, x, depth):
        nonlocal count
        if not b:
            return (1.0, ["E"])
        count += 1
        val = -5
        node = None
        best = -10
        z = x

        def exactscore(z):
            v = pack(j, None, z)
            s, m = scalar.verify(d, b, v, 7, 2.0e-6)
            return s, ["Q", 7, 2.0e-6, v]

        if not depth and key == "" and cached(j, i).exists():
            x = np.load(cached(j, i))
        for num, it in enumerate(
            ([(0, 0, 410, 540, 120)] if not depth else [(0, 180, 270, 120, 0)])
            + [(0, 0, 540, 650, 210)]
        ):
            x, r = fit.optimize(j, x, b, it)
            if r[0] > best:
                best = r[0]
                z = x
            if r[0] < floor - 0.002:
                break
            if r[0] < floor + 0.00005:
                continue
            vec = fit.vector(x)
            v = d.score(b, vec, 88) / (int(vec[991]) * 2**28)
            if v > val:
                val = v
                node = ["L", 88, vec.tolist()]
            if val > floor:
                return val, node
            if num or v > floor - 0.0012:
                v, node1 = exactscore(x)
                if v > val:
                    val = v
                    node = node1
                if val > floor:
                    return val, node
        if count >= limit or depth >= int(os.getenv("DEPTH", 6)):
            if not node:
                val, node = exactscore(z)
            return val, node
        opts = []
        for t in d.edges:
            l, r = b[t]
            for k, q in enumerate(
                [510000 if T[t] < 0.55 else 555000, 585000, 400000, 610000, 475000, 652000]
            ):
                if not l + 15500 < q < r - 15500:
                    continue
                pr = k + abs(T[t] - 0.52)
                if T[t] > 0.65:
                    pr += 0.9
                if r <= 440000:
                    pr = 0.35 + abs(T[t] - 0.5)
                opts.append((pr, t, q))
        if not opts:
            return exactscore(z)
        _, t, q = min(opts)
        l, h = split(d, b, t, q)
        v1, p = visit(l, z, depth + 1)
        v2, s = visit(h, z, depth + 1)
        if min(v1, v2) > val:
            return min(v1, v2), ["B", t, q, p, s]
        return val, node

    z, node = visit(c, yy, 0)
    if z > max(score, old):
        file.write_text(json.dumps(["replace", z, node], separators=(",", ":")))
    else:
        file.write_text(json.dumps(["keep", max(old, score)]))
    print(
        j,
        i,
        key or "-",
        round(max(score, old), 7),
        round(max(old, z, score), 7),
        count,
        round(time.process_time() - t0, 2),
        flush=True,
    )


if __name__ == "__main__":
    os.environ["FITTER"] = str(tree / "prune/plain.so")
    fit.setup()
    kernel.init()
    kernel.init_fine()
    scalar.init()
    templates = {j: template(j) for j in data}
    todo = sorted(collect(), key=lambda x: x[3])
    print(len(todo), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(solve, todo, chunksize=1)
