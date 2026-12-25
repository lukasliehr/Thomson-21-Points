"""Parallel subdivision for the last large sets of weak edges."""

from contactfit import *
from treefit import split
from itertools import product

saved = here / "build" / "weak"
candidates = [
    (1, 74, 112, 138, 207),
    (1, 74, 138, 161, 207),
    (20, 79, 90, 140, 190),
    (1, 74, 138, 207),
]


def section(i):
    S = candidates[i]
    root = folder / "3" / ("c" + "-".join(map(str, S)))
    path = saved / str(i)
    path.mkdir(exist_ok=True, parents=True)
    d, b, keys = data[3]
    b = exact(d, b, S)
    T = templates[3]
    queue = [
        (t, 505000 if T[t] < 0.55 else 540000)
        for t in sorted(d.edges, key=lambda p: T[p])
        if T[t] < 0.60 and t not in S
    ]
    return root, path, d, b, queue[:4], T


def work(job):
    i, key = job
    root, path, d, c, queue, T = section(i)
    if root.with_suffix(".json").exists():
        return True
    y = np.load(root.with_suffix(".npy"))
    for t, (slot, val) in zip(key, queue):
        c = split(d, c, slot, val)[t]
    count = 0
    limit = int(os.getenv("NODES", 80))
    start = time.process_time()

    def solve(b, y, p):
        nonlocal count
        f = path / ("r" + p)
        if f.exists():
            return json.loads(f.read_text())
        if b is None:
            return ["E"]
        if count >= limit:
            return
        count += 1
        z = y.copy()
        best = -1
        score = None
        for num, it in enumerate(
            ([(0, 610, 670, 260, 0)] if len(p) == 4 else [(0, 240, 350, 120, 0)])
            + [(0, 0, 780, 650, 160), (0, 0, 0, 970, 750)]
        ):
            y, r = fit.optimize(3, y, b, it)
            if r[0] > best:
                best = r[0]
                z = y
            if r[0] < -0.00175:
                break
            if r[0] < 0.00015:
                continue
            x = fit.vector(y)
            cap = 0 if r[0] > 0.007 else 94
            for high in [False, True]:
                score = d.score(b, x, cap, high) / 2**52
                if score > 0:
                    obj = ["H" if high else "L", cap, x.tolist()]
                    f.write_text(json.dumps(obj))
                    return obj
                if score < -0.00145:
                    break
            if score < -0.003:
                break
        if len(p) >= 23:
            print(i, p, "deep", best, score, flush=True)
            return
        pool = []
        for t in d.edges:
            l, h = b[t]
            for k, v in enumerate([543000, 583000, 390000, 605000, 470000, 630000, 655000, 695000]):
                if not l + 16000 < v < h - 16000:
                    continue
                pr = k + T[t]
                if v == 543000 and l >= 500000:
                    continue
                if v == 543000 and T[t] > 0.66:
                    pr += 4
                if v == 583000 and T[t] > 0.68:
                    pr += 3
                if h <= 440000:
                    pr = 2.3 - abs(T[t] - 0.52)
                pool.append((pr, t, v))
        if not pool:
            return
        _, t, v = min(pool)
        low, high = split(d, b, t, v)
        left = solve(low, z, p + "0")
        right = solve(high, z, p + "1")
        if not left or not right:
            return
        node = ["B", t, v, left, right]
        f.write_text(json.dumps(node))
        return node

    label = "".join(map(str, key))
    tree = solve(c, y, label)
    print(
        i,
        label,
        "pass" if tree else "open",
        count,
        round(time.process_time() - start, 1),
        flush=True,
    )
    return bool(tree)


def join(i):
    root, path, d, c, queue, T = section(i)
    if root.with_suffix(".json").exists():
        return

    def read(prefix=""):
        if len(prefix) == 4:
            return json.loads((path / ("r" + prefix)).read_text())
        return ["B", *queue[len(prefix)], read(prefix + "0"), read(prefix + "1")]

    try:
        node = read()
    except FileNotFoundError:
        return
    root.with_suffix(".json").write_text(json.dumps(node, separators=(",", ":")))
    print("Packed", i, candidates[i], flush=True)


if __name__ == "__main__":
    data = inputs()
    templates = {3: template(3)}
    fit.setup()
    kernel.init()
    kernel.init_fine()
    jobs = [
        (i, p)
        for p in product([1, 0], repeat=4)
        for i in [1, 2, 0, 3]
        if not section(i)[0].with_suffix(".json").exists()
    ]
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 12))) as team:
        for i, k in enumerate(team.imap_unordered(work, jobs, chunksize=1)):
            if i % 5 == 0:
                for t in range(4):
                    join(t)
    for t in range(4):
        join(t)
