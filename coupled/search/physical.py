"""Optional proposal of complete trees. Only the replay is an acceptance test."""

from models import *
import scalar
from probe import pack
import kernel
from treefit import split
from contacts import digest
import lzma


def menu():
    for j in (3, 7, 8):
        d = data[j][0]
        for i, S in enumerate(patterns[str(j)]["changes"]):
            if len(S) > 4 or sum(t not in d.edges for t in S) >= 2:
                continue
            R = set(d.edges) - {t if t in d.edges else d.edges[d.inc[t][0]] for t in S}
            if sum(sum(k in pairs[e] for e in R) == 4 for k in range(21)) >= 3:
                continue
            if len(S) + sum(t not in d.edges for t in S) == 5:
                continue
            yield j, i


def cached(j, i):
    return here / f"build/base{j}.{i}.npy"


def single(job):
    j, i = job
    out = here / "build" / f"tree{j}-{i}"
    d, b, old = problem(j, i)
    S = patterns[str(j)]["changes"][i]
    y = np.load(cached(j, i)) if cached(j, i).exists() else old
    T = templates[j].copy()
    T[d.edges] = np.load(here / f"build/physical{j}.{i}.npy")
    count = 0
    limit = int(os.getenv("NODES", 55))
    start = time.process_time()

    def solve(c, y, path):
        nonlocal count
        if c is None:
            return ["E"]
        f = out / ("r" + path)
        if f.exists():
            obj = json.loads(f.read_text())
            if obj[0] != "B":
                return obj
            _, t, v = obj
            z = np.load(str(f) + ".npy")
        else:
            if count >= limit:
                return
            count += 1
            z = y.copy()
            best = -1
            score = None
            for num, it in enumerate(
                ([(0, 0, 500, 630, 360)] if not path else [(0, 235, 315, 120, 0)])
                + [(0, 0, 730, 620, 180), (0, 0, 0, 980, 590)]
            ):
                y, r = fit.optimize(j, y, c, it)
                if r[0] > best:
                    best = r[0]
                    z = y
                if r[0] < -0.0024:
                    break
                if r[0] < 0.00015:
                    continue
                x = fit.vector(y)
                cap = 0 if r[0] > 0.007 else 94
                for high in [False, True]:
                    score = d.score(c, x, cap, high) / 2**52
                    if score > 0:
                        node = ["H" if high else "L", cap, x.tolist()]
                        f.write_text(json.dumps(node, separators=(",", ":")))
                        return node
                    if score < -0.00145:
                        break
                if -0.00165 < score <= 0 and num:
                    v = pack(j, None, y)
                    s, _ = scalar.verify(d, c, v, 8, 0.0000004)
                    if s > 0:
                        node = ["Q", 8, 0.0000004, v]
                        f.write_text(json.dumps(node, separators=(",", ":")))
                        return node
                if score < -0.003:
                    break
            if len(path) >= int(os.getenv("DEPTH", 13)):
                return
            opts = []
            for e, t in enumerate(d.edges):
                l, h = c[t]
                q = d.opp[e]
                target = T[t]
                for n, v in enumerate(
                    [
                        510000 if target < 0.55 else 545000,
                        578000,
                        390000,
                        605000,
                        470000,
                        635000,
                        680000,
                    ]
                ):
                    if not l + 15500 < v < h - 15500:
                        continue
                    pr = n + abs(target - 0.51)
                    if q in S:
                        pr += 0.6
                    if target > 0.66 and n < 2:
                        pr += 2
                    if h <= 440000:
                        pr = 1.5 + abs(target - 0.53)
                    opts.append((pr, t, v))
            if not opts:
                return
            _, t, v = min(opts)
            np.save(str(f) + ".npy", z)
            f.write_text(json.dumps(["B", t, v]))
        l, h = split(d, c, t, v)
        left = solve(l, z, path + "0")
        if not left:
            return
        right = solve(h, z, path + "1")
        if right:
            return ["B", t, v, left, right]

    out.mkdir(exist_ok=True)
    obj = solve(b, y, "")
    if obj:
        (out / "closed").write_text(
            json.dumps(
                [j, i, S, d.row[:-1].decode(), digest(data[j][1]), obj], separators=(",", ":")
            )
        )
    print(j, i, "pass" if obj else "open", count, round(time.process_time() - start, 3), flush=True)


if __name__ == "__main__":
    os.environ["FITTER"] = (
        str(tree / "prune/plain.so") if (tree / "prune/plain.so").exists() else "speed.so"
    )
    fit.setup()
    kernel.init()
    kernel.init_fine()
    scalar.init()
    templates = {j: template(j) for j in data}
    gaps = {
        (int(j), int(i)): float(v)
        for j, i, v, *r in [
            line.split() for line in Path("energytest.log").read_text().splitlines()
        ]
    }
    jobs = sorted(
        [
            p
            for p in menu()
            if p in gaps
            and p != (3, 17)
            and gaps[p] >= float(os.getenv("MINENERGY", 0.009))
            and not (set(patterns[str(p[0])]["changes"][p[1]]) - set(data[p[0]][0].edges))
            and not (here / "build" / ("tree%d-%d" % p) / "closed").exists()
        ],
        key=lambda p: -gaps[p],
    )
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(single, jobs, chunksize=1)
