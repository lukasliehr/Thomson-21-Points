"""Generate candidate embeddings into the plane maps of the current list."""

from pathlib import Path
import sys, json, subprocess

here = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(here.parent))
from coupled.residual import maps, rec, pairs, data, slot


def run():
    ids = json.load(open(here / "live.json"))["map_indices"]
    by_r = {tuple(map(tuple, maps[k]["R"])): k for k in ids}
    target = data[8][0]
    p = rec["permutations"]["8"]
    T = [(a, b) for a, b in pairs if slot(p[a], p[b]) in target.edges]
    q = int(sys.argv[1])
    seq = [q] + [v for e in T for v in e]
    for r, k in sorted(by_r.items(), key=lambda x: len(x[0])):
        seq += [k, len(r)] + [v for e in r for v in e]
    z = subprocess.run(
        [str(here / "build/common")],
        input=" ".join(map(str, seq)),
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    (here / "build/common.txt").write_text(z.stdout)
    rows = iter(z.stdout.splitlines())
    opts = {}
    for _ in by_r:
        k, n = map(int, next(rows).split())
        a = {}
        for i in range(n):
            key, *P = map(int, next(rows).split())
            a[key] = P
        opts[k] = a
        print(k, n, min([v.bit_count() for v in a] or [100]), flush=True)
    adj = [{v for e in T if i in e for v in e if v != i} for i in range(21)]
    bad = [
        sum(
            1 << j
            for j, (x, y) in enumerate(T)
            if i != j
            and len({u, v, x, y}) == 3
            and all(set([u, v, x, y]) - {z} <= adj[z] for z in {u, v, x, y})
        )
        for i, (u, v) in enumerate(T)
    ]

    def test(mask):
        if mask.bit_count() > q:
            return False
        return all(not mask & bad[i] for i in range(57) if mask >> i & 1) and all(
            sum(k in e for i, e in enumerate(T) if not mask >> i & 1) >= 4 for k in range(21)
        )

    current = {0}
    for k in sorted(opts, key=lambda k: len(opts[k])):
        new = set()
        for h in current:
            if any(h & z == z for z in opts[k]):
                new.add(h)
                continue
            for z in opts[k]:
                if test(z | h):
                    new.add(z | h)
        current = set()
        for h in sorted(new, key=int.bit_count):
            if all(h & z != z for z in current):
                current.add(h)
        print(k, len(current), min([v.bit_count() for v in current] or [100]), flush=True)
        if not current:
            break
    solutions = []
    for h in sorted(current, key=lambda v: (v.bit_count(), v)):
        pick = {k: next(p for z, p in a.items() if z & h == z) for k, a in opts.items()}
        solutions.append([[e for i, e in enumerate(T) if h >> i & 1], pick])
    print("solutions", len(solutions), [t[0] for t in solutions[:4]])
    (here / "build/common.json").write_text(json.dumps(solutions, separators=(",", ":")))


if __name__ == "__main__":
    run()
