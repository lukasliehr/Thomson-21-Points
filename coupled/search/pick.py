"""Select embeddings for the 51-edge common subgraph."""

from pathlib import Path
import sys, json, itertools

here = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(here.parent))
from coupled.residual import maps, data, rec, slot, pairs, selection, chart, star, C
from coupled.palette import choose, mask, edges


def main():
    sol = json.load(open(here / "build/common.json"))
    kv = {
        tuple(map(tuple, maps[k]["R"])): k
        for k in json.load(open(here / "live.json"))["map_indices"]
    }
    d = data[8][0]
    p = rec["permutations"]["8"]
    T = [(a, b) for a, b in pairs if slot(p[a], p[b]) in d.edges]
    rows = iter((here / "build/common.txt").read_text().splitlines())
    opts = {}
    for _ in kv:
        k, n = map(int, next(rows).split())
        a = []
        for i in range(n):
            key, *P = map(int, next(rows).split())
            a.append((key, P))
        opts[k] = a
    by_key = {}
    labels = {}
    for k, item in enumerate(maps):
        for j, i, p in item["members"]:
            if (j, i) in selection:
                labels[j, i] = (k, p)
                by_key[k] = kv[tuple(map(tuple, item["R"]))]
    results = []
    for ix, (rm, _) in enumerate(sol):
        delete = set(map(tuple, rm))
        if len(delete) != 6:
            continue
        H = set(T) - delete
        D = sum(1 << i for i, e in enumerate(T) if e in delete)
        cmask = mask(H)
        comp = {}
        for k, r in by_key.items():
            G = maps[k]["G"]
            rows = []
            for key, perm in opts[r]:
                if key & D != key:
                    continue
                inv = [perm.index(j) for j in range(21)]
                v = sum(1 << slot(inv[x], inv[y]) for x, y in G)
                if v & cmask != cmask:
                    continue
                rows.append((v ^ cmask, perm))
            assert rows
            comp[k] = rows
        minsets = choose({k: {m for m, p in val} for k, val in comp.items()})
        v = min(minsets, key=lambda q: (q.bit_count(), q))
        perms = {k: next(p for q, p in c if q & v == q) for k, c in comp.items()}
        words = set()
        probs = {}
        for (j, i), (k, p) in labels.items():
            d = data[j][0]
            m = [p[h] for h in perms[k]]
            key = tuple(int(slot(m[x], m[y]) not in d.edges) for x, y in sorted(delete))
            words.add(key)
            probs[j, i] = key
        faces = [
            t
            for t in itertools.combinations(range(21), 3)
            if set(itertools.combinations(t, 2)) <= H
        ]

        def depth(root):
            A = set(root)
            n = 0
            while True:
                add = {i for t in faces if len(A & set(t)) == 2 for i in t if i not in A}
                if not add:
                    return 21 - len(A), n
                A |= add
                n += 1

        dep = min(depth(f) for f in faces)
        rank = (v.bit_count(), dep[0], len(words), len(star - H), dep[1], len(C - H), ix)
        results.append([rank, rm, edges(v), perms])
    results.sort()
    print("leaders")
    for r, m, v, p in results[:8]:
        print(r, m, v)
    for k in range(6):
        print("min", k, min(r[k] for r, *_ in results))
    (here / "build/overview.json").write_text(json.dumps(results, separators=(",", ":")))


if __name__ == "__main__":
    main()
