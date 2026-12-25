from base import *

sys.path.insert(0, str(home))
import lower
from collections import Counter

goal = float(os.getenv("GOAL", "-.00999"))
stage = home / "build" / os.getenv("SET", "improve")


def idof(j, i, k):
    return stage / f"{j}.{i}.{k}.json"


def weights(v):
    if v[0] == "Q":
        return np.array(v[-1][:1391]) / 2**34
    return restore(v[-1])


def improve(item):
    j, i, key, b, t0 = item
    path = idof(j, i, key)
    if path.exists():
        return
    start = time.process_time()
    old = prior[j, i, key]
    if old >= goal:
        return
    z = weights(t0)
    d = data[j][0]
    n = 0
    limit = int(os.getenv("NODES", 18))

    def visit(c, z, lvl):
        nonlocal n
        if not c:
            return 1, ["E"]
        n += 1
        best = -1
        node = None
        for m, it in enumerate(
            ([(0, 0, 0, 300, 235)] if not lvl else [(0, 0, 185, 155, 0)]) + [(0, 0, 0, 320, 270)]
        ):
            z, a = fit.optimize(j, z, c, it)
            st = 4 if it[4] else 3
            if a[0] < goal - 0.0013:
                break
            if a[0] < goal + 0.0003:
                continue
            if a[0] > goal + 0.002:
                u = fit.vector(z)
                val = d.score(c, u, 88) / (int(u[991]) * 2**28)
                if val > goal:
                    return val, ["L", 88, u.tolist()]
            if m or a[0] > goal + 0.0008:
                w = pack(j, None, z)
                s = scalar.verify(d, c, w, 7, 1.0e-6)[0]
                if s > best:
                    best, node = s, ["Q", 7, 1.0e-6, w]
                if s >= goal:
                    return best, node
        if n >= limit or lvl >= int(os.getenv("DEPTH", 7)):
            return best, node
        pick = balance.opts(d, c, balance.spread(st))
        if not pick:
            return best, node
        _, u, h = pick[0]
        u, h = int(u), int(h)
        L, R = branches.children(d, c, u, h)
        r, p = visit(L, z, lvl + 1)
        if p and r > best and n < limit:
            s, q = visit(R, z, lvl + 1)
            if q and min(r, s) > best:
                return min(r, s), ["B", u, h, p, q]
        return best, node

    v, node = visit(b, z, 0)
    if v <= old or not node:
        node = None
        v = old
    path.write_text(json.dumps([v, node], separators=(",", ":")))
    print(
        j, i, key, n, round(old, 7), round(v, 7), round(time.process_time() - start, 2), flush=True
    )


def load():
    global prior
    prior = {(j, i, k): v for j, i, k, v in json.loads((home / "build/values.json").read_text())}
    lower.init()
    balance.setup()
    stage.mkdir(exist_ok=True)
    return sorted(
        [
            entry
            for entry in lower.tasks()
            if prior[entry[:3]] < goal and not idof(*entry[:3]).exists()
        ],
        key=lambda k: prior[k[:3]],
    )


if __name__ == "__main__":
    q = load()
    print("Jobs", len(q), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        team.map(improve, q[: int(os.getenv("COUNT", 5000))], chunksize=1)
