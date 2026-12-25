"""Reprice single terminal nodes keyed by their verified paths."""

import repair, assemble
from balance import *


def price():
    repair.costs = {
        (j, i, k): v for j, i, k, v in json.loads((here / "build/signed.json").read_text())
    }
    lookup = {(j, i): t for j, i, *_, t in assemble.items(here / "build/old-signed.xz")}
    jobs = []
    for (j, i, k), cost in repair.costs.items():
        if cost >= target or (j, i) in {(8, 14), (8, 35), (3, 146), (3, 173), (7, 35)}:
            continue
        d, b, y = problem(j, i)
        t = lookup[j, i]
        for ch in k:
            bit = int(ch)
            b = split(d, b, t[1], t[2])[bit]
            t = t[3 + bit]
        assert t[0] in ("L", "H", "Q")
        jobs.append((j, i, k, cost, t, b))
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(repair.repair, jobs, chunksize=1)


def combine():
    done = set(assemble.sources(False))
    records = []
    scores = {(j, i, k): v for j, i, k, v in json.loads((here / "build/signed.json").read_text())}
    stats = []
    for j, i, *meta, node in assemble.items(here / "build/old-signed.xz"):
        if (j, i) in done:
            continue

        def walk(v, key):
            if v[0] == "B":
                return v[:3] + [walk(v[3 + n], key + str(n)) for n in range(2)]
            if v[0] == "E":
                return v
            score = scores[j, i, key]
            for name in ["price", "improve"]:
                f = here / "build" / name / f"{j}.{i}" / ("p" + key)
                if f.exists():
                    row = json.loads(f.read_text())
                    if row[0] == "replace" and row[1] > score:
                        score = row[1]
                        v = row[2]
            stats.append((score, j, i, key))
            return v

        records.append([j, i, *meta, walk(node, "")])
    print("Weakest", sorted(stats)[:15], flush=True)
    if "save" in sys.argv:
        tmp = here / "build/signed-next.xz"
        assemble.save(tmp, records)
        tmp.replace(here / "signed.xz")


if __name__ == "__main__":
    if "run" in sys.argv:
        setup()
        price()
    else:
        combine()
