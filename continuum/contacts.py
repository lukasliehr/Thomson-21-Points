"""Refine each admissible collection of .44 contacts without assuming uniqueness of a partner."""

from conflicts import *
from patterns import count


def patterns():
    data = json.loads((here / "remaining.json").read_text())
    bad = json.loads((here / "forbidden.json").read_text())
    result = {}
    for j in ("3", "7", "8"):
        out = set()
        count(int(j), data["permutations"][j], data["intervals"][j], bad[j], out)
        result[int(j)] = out
    return result


def exact(d, b, S):
    c = [r.copy() for r in b]
    g = set(d.edges) ^ set(S)
    adj = [set() for _ in range(21)]
    for t, (i, k) in enumerate(pairs):
        if t in g:
            adj[i].add(k)
            adj[k].add(i)
            c[t][0] = max(c[t][0], 440000)
        else:
            c[t][1] = min(c[t][1], 440000)
    if not d.refine(c):
        return None
    for t, (i, k) in enumerate(pairs):
        common = adj[i] & adj[k]
        if not common:
            if t in g:
                c[t][0] = max(c[t][0], 600000)
            else:
                c[t][1] = min(c[t][1], 20000)
        elif t not in g:
            for m in range(1, len(common) + 1):
                for sub in combinations(sorted(common), m):
                    l = sum(c[slot(v, a)][0] for a in sub for v in (i, k))
                    h = m * 10**6 + 2 * sum(c[slot(u, v)][1] for u, v in combinations(sub, 2))
                    if h <= 0:
                        return None
                    c[t][0] = max(c[t][0], l * l // (2 * h) - 10**6)
    return c if d.refine(c) else None


def validate():
    import branches, kernel, lzma, os, time, multiprocessing as mp

    start = time.monotonic()
    kernel.init()
    kernel.init_fine()
    data = inputs()
    branches.domains = {j: r[0] for j, r in data.items()}
    active = patterns()
    obj = json.loads(lzma.decompress((here / "contacts.xz").read_bytes()))
    assert set(obj) == set(map(str, data))
    out = {}
    total = 0
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        for j, (d, b, keys) in data.items():
            assert all(t in d.edges or len(d.inc[t]) == 1 for t in keys)
            graph, h, cert = obj[str(j)]
            assert graph.encode() + b"\n" == d.row and h == digest(b)
            closed = set()
            jobs = []
            for row, node in cert:
                assert all(type(t) == int and t in keys for t in row)
                S = tuple(row)
                assert S in active[j] and S not in closed
                orb = images(d, b, S)
                assert S == min(orb) and orb <= active[j]
                branches.descend(d, exact(d, b, S), node, jobs)
                closed.update(orb)
            checks = team.map(branches.charge, sorted(jobs, key=lambda p: not p[-1]), chunksize=1)
            total += len(checks)
            keep = active[j] - closed
            reps = sorted({min(images(d, b, S)) for S in keep}, key=lambda s: (len(s), s))
            assert () in keep and set.union(*(images(d, b, S) for S in reps)) == keep
            assert all(exact(d, b, S) is not None for S in reps)
            out[j] = {"record": graph, "labelled_count": len(keep), "changes": reps}
            print(
                "PASS case",
                j,
                "hypotheses",
                len(active[j]),
                "proofs",
                len(cert),
                "comparisons",
                len(jobs),
                "fine",
                sum(t[-1] for t in jobs),
                "min_numerator",
                min(z for z, s in checks),
                "cpu",
                round(sum(t for _, t in checks), 3),
                flush=True,
            )
            print(
                "Open",
                j,
                "labelled",
                len(keep),
                "representatives",
                len(reps),
                "sizes",
                sorted((n, sum(len(s) == n for s in reps)) for n in set(map(len, reps))),
                flush=True,
            )
    print("PASS", total, "comparisons, wall %.3f seconds" % (time.monotonic() - start))
    return out


def subproblem(j, i):
    data = json.loads((here / "open_patterns.json").read_text())[str(j)]
    d, b, keys = inputs()[j]
    assert data["record"].encode() + b"\n" == d.row
    s = data["changes"][i]
    c = exact(d, b, s)
    assert c is not None
    r = json.loads((here / "remaining.json").read_text())
    p = r["permutations"][str(j)]

    def common(t):
        u, v = pairs[t]
        return sorted([p.index(u), p.index(v)])

    intervals = [c[slot(p[u], p[v])] for u, v in pairs]
    return dict(
        case=j,
        representative=i,
        word=r["words"][str(j)],
        weak=[common(t) for t in s if t in d.edges],
        promoted=[common(t) for t in s if t not in d.edges],
        scale=10**6,
        coordinate_box=[[u, v, *intervals[slot(u, v)]] for u, v in r["coordinates"]],
        intervals=intervals,
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--show", type=int, nargs=2, metavar=("CASE", "INDEX"))
    args = parser.parse_args()
    if args.show:
        print(json.dumps(subproblem(*args.show)))
    else:
        text = json.dumps(validate(), separators=(",", ":")) + "\n"
        path = here / "open_patterns.json"
        if args.save:
            path.write_text(text)
        else:
            assert text == path.read_text()
