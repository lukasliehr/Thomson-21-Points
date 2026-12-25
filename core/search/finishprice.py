from upgrade import *
import repair, lzma


def costs():
    return {(j, i, k): v for j, i, k, v in json.loads((here / "build/values.json").read_text())}


def best(j, i, key, old):
    val, t = old, None
    for folder in ["gain", "metric"]:
        f = here / "build" / folder / f"{j}.{i}.{key}.json"
        if f.exists():
            v, n = json.loads(f.read_text())
            if v > val and n is not None:
                val, t = v, n
    f = here / f"build/sub/{j}.{i}/p{key}"
    if f.exists():
        p = json.loads(f.read_text())
        if len(p) == 3 and p[0] == "replace" and p[1] > val:
            val, t = p[1:]
    return val, t


def assemble():
    rows = []
    summary = []
    for (j, i, k), a in costs().items():
        v, node = best(j, i, k, a)
        if a < goal and node is not None:
            rows.append([j, i, k, node])
        else:
            v = a
        summary.append((v, j, i, k))
    print("Weakest", sorted(summary)[:14], flush=True)
    print("Count", len(rows), "below goal", sum(v < goal for v, *_ in summary), flush=True)
    if "save" in sys.argv:
        (here / "delta.xz").write_bytes(
            lzma.compress(json.dumps(rows, separators=(",", ":")).encode(), preset=3)
        )


def splitall():
    proof.begin()
    balance.setup()
    repair.target = goal
    repair.stage = here / "build/sub"
    scores = costs()
    repair.costs = scores
    todo = []
    for j, i, k, b, t, r in leaves():
        if scores[j, i, k] >= goal:
            continue
        if not (here / f"build/metric/{j}.{i}.{k}.json").exists():
            continue
        v, n = best(j, i, k, scores[j, i, k])
        if v >= goal:
            continue
        c = tighten(proof.data[j][0], b, r)
        if c:
            todo.append((j, i, k, v, t, c))
    print(len(todo), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as pool:
        pool.map(repair.repair, sorted(todo, key=lambda r: r[3]), chunksize=1)


if __name__ == "__main__":
    if "run" in sys.argv:
        splitall()
    else:
        assemble()
