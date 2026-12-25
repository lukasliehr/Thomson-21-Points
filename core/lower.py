"""Independent quantitative extension on the exact complement. Use original signed paths."""

from states import *
from fractions import Fraction
import hashlib, sys


def down(v):
    a = (v.numerator * 10**10 - 1) // v.denominator
    return f"{a // 10**10}.{a % 10**10:010d}"


def main():
    proof.begin()
    t0 = time.monotonic()
    sub = {}
    for j, i, k, t in proof.load(here / "delta.xz"):
        assert type(j) == type(i) == int and type(k) == str and (j, i, k) not in sub
        sub[j, i, k] = t
    count = len(sub)
    jobs = []
    ids = []
    nodes = 0
    for j, i, key, c, t, r in leaves():
        nodes += 1
        b = tighten(proof.data[j][0], c, r)
        if b is None:
            continue
        row = sub.pop((j, i, key), t)
        begin = len(jobs)
        proof.descend(proof.data[j][0], b, row, jobs)
        ids.extend([(j, i, key)] * (len(jobs) - begin))
    assert nodes == 3548 and not sub
    assert {(j, i) for j, i, k in ids} == set(ta.rec)
    print(
        "PASS",
        nodes,
        "old leaves,",
        count,
        "substitutions,",
        len(jobs),
        "final comparisons",
        flush=True,
    )
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        rep = team.map(proof.one, jobs, chunksize=1)
    result = []
    for j, i in sorted(ta.rec):
        out = [
            (proof.U + v, z)
            for (a, e, z), (v, _, _) in zip(ids, rep, strict=True)
            if (a, e) == (j, i)
        ]
        v, k = min(out)
        result.append([j, i, down(v), k, len(out)])
    print("Leaf counts by method", sorted(Counter(k for v, t, k in rep).items()))
    for j in [3, 7, 8]:
        rows = [(v, i, k, n) for a, i, v, k, n in result if a == j]
        print(
            "Case", j, "rows", len(rows), "leaves", sum(n for *_, n in rows), "weakest", min(rows)
        )
    print("PASS minimum strictly above", min(v for j, i, v, k, n in result))
    print("CPU %.2f wall %.2f" % (sum(t for v, t, k in rep), time.monotonic() - t0))
    text = json.dumps(result, separators=(",", ":")) + "\n"
    f = here / "energy.json"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text


if __name__ == "__main__":
    main()
