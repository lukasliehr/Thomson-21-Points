from repair import *
from collections import Counter
import heapq


def root(j, i, p):
    return home / "build/finish" / f"{j}.{i}.{p}"


def resume(j, i, path):
    for n in range(len(path), 0, -1):
        parent = name(j, i, path[:n])
        r = root(j, i, path[:n])
        f = Path(str(parent) + ".state.npz")
        if not f.exists():
            continue
        d, b, _ = get(j, i, path[:n])
        for off, bit in enumerate(path[n:]):
            r = root(j, i, path[: n + off])
            v = json.loads(r.read_text())
            b = branches.children(d, b, v[1], v[2])[int(bit)]
            f = Path(str(r) + ".npz")
        return d, b, np.load(f)
    raise RuntimeError(path)


def step(key):
    j, i, path = key
    f = root(j, i, path)
    if f.exists():
        tag = json.loads(f.read_text())[0]
        return "done" if tag != "B" else "split"
    d, b, s = resume(*key)
    if not b:
        f.write_text('["E"]')
        return "done"
    tau = s["t"]
    y = s["y"]
    G = s["G"]
    scale = [9, 5, 3, 2]
    models.config(j, tau, scale, True)
    t = time.process_time()
    v = lifted(j, y, tau)
    z, _ = high.score(d, b, v, 9, 3e-7)
    if z > 0:
        f.write_text(json.dumps(["P", 9, 3e-7, v], separators=(",", ":")))
        return "done"
    ans = None
    best = -1e30
    for st, c in [(3, 195), (4, 360), (4, 490)]:
        y, r, G = remesh.refine(j, b, y, G, st, c)
        if r < best - 0.00006:
            continue
        v = lifted(j, y, tau)
        a, _ = high.score(d, b, v, 10, 5e-8)
        if a > 0:
            f.write_text(json.dumps(["P", 10, 5e-8, v], separators=(",", ":")))
            return "done"
        if a > best:
            ans = (y, G)
            best = a
        if best < -0.00045:
            break
    y, G = ans
    opt = options(d, b, G)
    if not opt or len(path) >= 52:
        print("OPEN", path, best)
        return "open"
    _, u, v = opt[0]
    np.savez(str(f) + ".npz", y=y, t=tau, G=G)
    f.write_text(json.dumps(["B", int(u), int(v)]))
    print(
        j,
        i,
        path[-15:],
        len(path),
        u,
        v,
        round(best, 7),
        round(time.process_time() - t, 1),
        flush=True,
    )
    return "split"


if __name__ == "__main__":
    setup()
    (home / "build/finish").mkdir(exist_ok=True)
    qs = []
    for a in sys.argv[1:]:
        j, i = map(int, a.split("."))
        for p in need(j, i):
            if not (home / f"build/redo/live{j}.{i}.{p}").exists():
                qs.append((j, i, p))
    print(len(qs), "roots", flush=True)
    counts = Counter()
    t0 = time.monotonic()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        busy = {}
        while qs or busy:
            for v, w in list(busy.items()):
                if w.ready():
                    tag = w.get()
                    counts[tag] += 1
                    del busy[v]
                    if tag == "split":
                        j, i, p = v
                        for c in "01":
                            qs.append((j, i, p + c))
            if time.monotonic() - t0 > int(os.getenv("BUDGET", 560)):
                if not busy:
                    break
            else:
                while qs and len(busy) < 2 * int(os.getenv("WORKERS", 6)):
                    job = qs.pop(0)
                    busy[job] = team.apply_async(step, (job,))
            if busy:
                time.sleep(0.12)
    print(counts, "pending", len(qs))
