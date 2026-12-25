"""Find simultaneous contact changes ruled out on the remaining intervals."""

from domain import *
import hashlib


def inputs():
    data = json.loads((here / "remaining.json").read_text())
    out = {}
    for j in (3, 7, 8):
        p = data["permutations"][str(j)]
        b = [None] * 210
        for (u, v), row in zip(pairs, data["intervals"][str(j)], strict=True):
            b[slot(p[u], p[v])] = row
        keys = [t for t, (l, h) in enumerate(b) if l < 440000 < h]
        out[j] = (Domain(j), b, keys)
    return out


def event(d, b, S):
    c = [r.copy() for r in b]
    for t in S:
        c[t][int(t in d.edges)] = 440000
    return c if d.refine(c) else None


def images(d, b, S):
    return {
        tuple(sorted(g[t] for t in S)) for g in d.perms if all(b[i] == b[g[i]] for i in range(210))
    }


def digest(b):
    return hashlib.sha256(np.array(b, "<i4").tobytes()).hexdigest()


def verify():
    """Each stored set excludes a conjunction independently of any other set."""
    import branches, kernel, lzma, os, time, multiprocessing as mp

    start = time.monotonic()
    kernel.init()
    kernel.init_fine()
    data = inputs()
    branches.domains = {j: r[0] for j, r in data.items()}
    path = here / "incompatible.xz"
    raw = json.loads(lzma.decompress(path.read_bytes()))
    assert set(raw) == set(map(str, data))
    result = {}
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        for j, (d, b, keys) in data.items():
            graph, h, witness = raw[str(j)]
            assert graph.encode() + b"\n" == d.row and h == digest(b)
            jobs = []
            bad = set()
            for S, proof in witness:
                assert all(type(t) == int and t in keys for t in S)
                assert 2 <= len(S) <= 7 and S == sorted(set(S))
                c = event(d, b, S)
                assert c is not None
                branches.descend(d, c, proof, jobs)
                bad.update(images(d, b, S))
            checks = team.map(branches.charge, sorted(jobs, key=lambda p: not p[-1]), chunksize=1)
            result[j] = [list(s) for s in sorted(bad, key=lambda s: (len(s), s))]
            print(
                "PASS case",
                j,
                "comparisons",
                len(checks),
                "fine",
                sum(t[-1] for t in jobs),
                "forbidden subsets",
                len(bad),
                "min_numerator",
                min((v for v, _ in checks), default=None),
                "cpu",
                round(sum(t for _, t in checks), 3),
                flush=True,
            )
    print("PASS forbidden changes together, wall %.3f seconds" % (time.monotonic() - start))
    return result


if __name__ == "__main__":
    text = json.dumps(verify(), separators=(",", ":")) + "\n"
    f = here / "forbidden.json"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text
