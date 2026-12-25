"""Generate signed subtrees improving the 390 earlier bounds, with checkpoints."""

from reach import *
import scalar
from probe import pack
from collections import Counter

target = float(os.getenv("TARGET", "-.01160"))
dest = here / "build/floors"
base = json.load(lzma.open(tree / "continuum/lower.xz"))


def restore(x):
    y = np.array(x) / 2**24
    r = y[991]
    y[:525] /= np.sqrt(r)
    y[525:] /= r
    y[945:991] = 0
    return y


def jobs():
    for k, items in base.items():
        j = int(k)
        for i, (S, t) in enumerate(items):
            if (here / f"build/tree{j}-{i}/closed").exists():
                continue
            if len(S) > 3:
                continue
            if sum(s not in data[j][0].edges for s in S) >= 2:
                continue
            lo = float(energy[k][i]) - 167.6416224
            if lo >= target:
                continue
            d, b, _ = problem(j, i)

            def walk(box, v, path):
                if v[0] != "B":
                    yield j, i, path, lo, box, v
                else:
                    for m, c in enumerate(split(d, box, v[1], v[2])):
                        yield from walk(c, v[3 + m], path + str(m))

            yield from walk(b, t, "")


def one(arg):
    j, i, key, old, c, parent = arg
    path = dest / f"{j}.{i}"
    path.mkdir(exist_ok=True, parents=True)
    file = path / ("p" + key)
    if file.exists():
        return
    t0 = time.process_time()
    d = data[j][0]
    T = templates[j]

    def val(b, y, cap, high=False):
        x = fit.vector(y)
        s = d.score(b, x, cap, high) / (int(x[991]) * 2**28)
        return s, ["H" if high else "L", cap, x.tolist()]

    if parent[0] == "E":
        return
    _, cap, v = parent
    yy = restore(v)
    score = d.score(c, np.array(v, "i4"), cap, parent[0] == "H") / (v[991] * 2**28)
    if score >= target:
        file.write_text(json.dumps(["keep", score]))
        return
    visited = 0
    limit = int(os.getenv("NODES", 55))

    def visit(b, x, depth):
        nonlocal visited
        if not b:
            return (1.0, ["E"])
        visited += 1
        z = x
        best = -1.0
        est = -10
        node = None
        if not depth and parent[0] == "L" and cached(j, i).exists() and key == "":
            z = np.load(cached(j, i))
        if not depth and key == "":
            x = z
        for num, it in enumerate(
            ([(0, 0, 430, 480, 100)] if not depth else [(0, 235, 310, 80, 0)])
            + [(0, 0, 600, 520, 240)]
        ):
            x, r = fit.optimize(j, x, b, it)
            if r[0] > est:
                est = r[0]
                z = x
            if r[0] < target - 0.003:
                break
            if r[0] < target + 0.0002:
                continue
            v, leaf = val(b, x, 75 if r[0] > target + 0.006 else 109)
            if v > best:
                best = v
                node = leaf
            if v >= target:
                return v, node
            if v > target - 0.00145 and num:
                v, leaf = val(b, x, 120, True)
                if v > best:
                    best = v
                    node = leaf
                if v >= target:
                    return v, node
        if visited >= limit or depth >= int(os.getenv("DEPTH", 9)):
            if not node:
                best, node = val(b, z, 95)
            return best, node
        opts = []
        for t in d.edges:
            l, h = b[t]
            for a, q in enumerate(
                [512000 if T[t] < 0.55 else 548000, 585000, 390000, 615000, 475000, 652000]
            ):
                if not l + 15500 < q < h - 15500:
                    continue
                pr = a + abs(T[t] - 0.52)
                if T[t] > 0.65:
                    pr += 0.9
                if h <= 440000:
                    pr = 0.35 + abs(T[t] - 0.5)
                opts.append((pr, t, q))
        if not opts:
            return val(b, z, 95)
        _, t, q = min(opts)
        l, h = split(d, b, t, q)
        v1, p = visit(l, z, depth + 1)
        if visited >= limit:
            if node:
                return best, node
            return val(b, z, 95)
        v2, s = visit(h, z, depth + 1)
        if min(v1, v2) > best:
            return min(v1, v2), ["B", t, q, p, s]
        if node:
            return best, node
        return val(b, z, 95)

    z, node = visit(c, yy, 0)
    if z > score:
        file.write_text(json.dumps(["replace", z, node], separators=(",", ":")))
    else:
        file.write_text(json.dumps(["keep", score]))
    print(
        j,
        i,
        key or "-",
        round(score, 7),
        round(max(z, score), 7),
        visited,
        round(time.process_time() - t0, 2),
        flush=True,
    )


if __name__ == "__main__":
    os.environ["FITTER"] = str(tree / "prune/plain.so")
    fit.setup()
    kernel.init()
    kernel.init_fine()
    templates = {j: template(j) for j in data}
    energy = json.load(open(tree / "continuum/energy.json"))
    todo = sorted(jobs(), key=lambda x: x[3])
    print(len(todo), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(one, todo, chunksize=1)
