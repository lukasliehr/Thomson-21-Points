"""Exact covering proof for a stream of continuous interval reductions."""

from domain import *
import kernel, lzma, time, os, multiprocessing as mp
from io import BytesIO


def check(job):
    j, steps = job
    start = time.process_time()
    d = Domain(j)
    b = d.root
    scores = []
    for i, step in enumerate(steps):
        t, k, v, cap = map(int, step[:4])
        assert b is not None and 0 <= cap <= 4000
        if t == -1:
            assert k == v == 0 and i + 1 == len(steps)
            event = b
        else:
            assert 0 <= t < 210 and k in (0, 1) and b[t][0] < v < b[t][1]
            event = d.child(b, t, k, v)
        assert event is not None
        score = d.score(event, step[4:], cap)
        assert score > 0, (j, i, t, k, v, score)
        scores.append(score)
        b = None if t < 0 else d.child(b, t, 1 - k, v, True)
    return j, b, len(scores), min(scores, default=None), time.process_time() - start


def verify(src, jobs):
    s = BytesIO(lzma.decompress(Path(src).read_bytes()))

    def read(n):
        buf = s.read(n)
        assert len(buf) == n
        return buf

    queue = []
    for j in jobs:
        assert read(37) == rows[j]
        n = int.from_bytes(read(4), "little")
        assert n <= 100000
        queue.append((j, np.frombuffer(read(1395 * 4 * n), "<i4").reshape(n, 1395)))
    assert not s.read(1)
    start = time.monotonic()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        results = sorted(team.map(check, sorted(queue, key=lambda it: -len(it[1])), chunksize=1))
    out = {}
    for j, b, n, margin, cost in results:
        print(
            "PASS",
            j,
            "closed" if b is None else "open",
            "comparisons",
            n,
            "min_numerator",
            margin,
            "cpu",
            round(cost, 3),
            flush=True,
        )
        if b is not None:
            out[j] = b
    print(
        "PASS", sum(t[2] for t in results), "comparisons in", len(results), "cases. Open", list(out)
    )
    print("CPU %.2f wall %.2f seconds" % (sum(t[-1] for t in results), time.monotonic() - start))
    return out


if __name__ == "__main__":
    kernel.init()
    if len(sys.argv) > 1:
        verify(sys.argv[1], list(map(int, sys.argv[2:])) or range(25))
    else:
        left = verify(here / "witness.xz", range(25))
        from export import finalize

        finalize(left)
