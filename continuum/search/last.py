"""Refinement of the six small diagonals in the last subbox of family 5."""

from redirect import *

tag = "11000000111"
loc = here / "build" / ("side5-" + tag)
folder = here / "build/last"


def initial():
    d, b, y, T = subbox(5, tag)
    steps = json.loads(loc.with_suffix(".partial").read_text())
    for t, v, node in steps:
        b = split(d, b, t, v)[1]
    y = np.load(str(loc) + ".npy")
    return d, b, y, T, steps


def root():
    d, b, y, T, steps = initial()
    keys = [2, 20, 97, 138, 161, 165, 190, 207]
    events = dict()
    for i, t in enumerate(keys):
        events["1" * i] = [t, 580000]
    # Treat individual active ranges in the remaining all-high orthant.
    for i, t in enumerate([188, 79, 206, 74, 105, 44]):
        events["1" * 8 + "0" * i] = [t, 470000]
    return events


def pack():
    d, b, y, T, steps = initial()
    events = root()

    def visit(path):
        if path not in events:
            return json.loads((folder / path).read_bytes())
        return ["B", *events[path], visit(path + "0"), visit(path + "1")]

    node = visit("")
    for t, v, lower in reversed(steps):
        node = ["B", t, v, lower, node]
    loc.write_text(json.dumps(node, separators=(",", ":")))
    print("Packed the last branch", flush=True)


def run(key):
    d, b, y, T, steps = initial()
    events = root()
    f = folder / key
    if f.exists():
        return True
    for i, c in enumerate(key):
        b = split(d, b, *events[key[:i]])[int(c)]
    start = time.process_time()
    count = 0

    def trial(c, y, path):
        nonlocal count
        if c is None:
            return ["E"]
        if count >= int(os.getenv("NODES", 100)):
            return
        count += 1
        stem = folder / ("r" + key + "-" + path)
        if stem.exists():
            return json.loads(stem.read_bytes())
        z = y.copy()
        best = -1
        score = -1
        for num, it in enumerate(
            [
                (0, 520, 720, 390, 0),
                (0, 0, 950, 960, 390),
                (0, 0, 0, 1400, 1310),
                (0, 0, 0, 0, 2500),
            ]
        ):
            u, r = fit.optimize(5, z, c, it)
            if r[0] >= best - 0.0005:
                z = u
            best = max(r[0], best)
            if r[0] < -0.002:
                break
            if r[0] < 0.0001:
                continue
            x = fit.vector(u)
            for hi, cap in [(False, 110), (True, 90)] if r[0] > 0.0013 else [(True, 90)]:
                v = d.score(c, x, cap, hi) / 2**52
                score = max(v, score)
                if v > 0:
                    out = ["H" if hi else "L", cap, x.tolist()]
                    stem.write_text(json.dumps(out))
                    print(
                        key,
                        path or "-",
                        out[0],
                        round(v, 7),
                        count,
                        round(time.process_time() - start, 2),
                        flush=True,
                    )
                    return out
                if v < -0.0027:
                    break
            if num == 1 and score < -0.00145:
                break
        pool = []
        for t in d.edges:
            l, h = c[t]
            for i, v in enumerate([580000, 470000, 390000, 605000, 440000, 630000, 655000]):
                if not l + 11000 < v < h - 11000:
                    continue
                if v == 580000 and T[t] > 0.645:
                    continue
                order = i + T[t]
                if v == 605000 and T[t] > 0.675:
                    order += 1.3
                if v == 390000 and T[t] < 0.5:
                    order -= 0.4
                pool.append((order, t, v))
        if not pool or len(path) >= 18:
            print(key, path, "open", best, score, flush=True)
            return
        _, t, v = min(pool)
        print(key, path or "-", "B", t, v, round(best, 7), round(score, 6), count, flush=True)
        a, b = split(d, c, t, v)
        left = trial(a, z, path + "0")
        if not left:
            return
        right = trial(b, z, path + "1")
        if not right:
            return
        out = ["B", t, v, left, right]
        stem.write_text(json.dumps(out))
        return out

    node = trial(b, y, "")
    if not node:
        print(key, "FAILED", count, flush=True)
        return False
    f.write_text(json.dumps(node, separators=(",", ":")))
    print(key, "CLOSED", count, round(time.process_time() - start, 2), flush=True)
    return True


if __name__ == "__main__":
    folder.mkdir(exist_ok=True)
    if "--pack" in sys.argv:
        pack()
        raise SystemExit
    kernel.init()
    kernel.init_fine()
    fit.setup()
    events = root()
    keys = sorted(
        [path + i for path in events for i in "01" if path + i not in events],
        key=lambda s: -(len(s) + 5 * (s in ("10", "1110", "111110"))),
    )
    print(keys, flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        report = team.map(run, keys, chunksize=1)
    if all(report):
        pack()
