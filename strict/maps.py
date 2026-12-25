"""Verify the contact-58 double crossings, and cuts on all 54 uncrossed contacts."""

if __package__:
    from . import check as proof
else:
    import check as proof
import os, json, lzma, sys, time
from collections import Counter
import multiprocessing as mp

here = proof.here
from kernel import slot, pairs
from core import states as st
from core import tasks as ta
import branches
from contacts import digest
from switches import graphs

indices = [71, 72]
limit = 501000


def shape(i):
    Q = ta.rec[8, i]
    p = Q["to_record"]
    T, G, R, marks = graphs(Q)
    assert Q["map_id"] == 145 and Q["word"] in ["111", "100"]
    assert R == set(map(tuple, ta.chart["edges"])) and len(R) == 54 and len(G) == 58
    assert (0, 2) in T - G and (1, 5) not in T | G
    keep = {slot(p[x], p[y]) for x, y in R}
    return sorted(keep), slot(p[0], p[15])


def readcut(i, t, p):
    return json.loads((here / f"build/shape/8.{i}.{t}.{p}.{limit}").read_text())


def archive():
    roots = st.original()
    out = []
    for i in indices:
        paths = json.loads((here / f"build/{i}.deep").read_text())

        def store(key):
            if key in paths:
                return ["O"]
            if not any(k.startswith(key) for k in paths):
                return proof.children(8, i, key)
            node = json.loads((proof.tree / f"flux/build/return/8.{i}/r{key}").read_text())
            assert node[0] == "B" and len(node) == 3
            return node + [store(key + s) for s in "01"]

        node = store("")
        d = ta.data[8][0]
        openrows = {}
        pool = []
        parents = {}
        walk(d, roots[8, i], node, "", pool, openrows, parents)
        H, e = shape(i)
        cuts = {}
        hull = ta.hull(d, [(b,) for b in parents.values()])
        for t in H:
            if t == e or hull[t][0] >= limit:
                continue
            if (here / f"build/shape/8.{i}.{t}.C.{limit}").exists():
                cuts[f"C.{t}"] = readcut(i, t, "C")
        for path, b in openrows.items():
            for t in H:
                if b[t][0] < limit and f"C.{t}" not in cuts:
                    cuts[f"{path}.{t}"] = readcut(i, t, path)
        out.append([i, digest(roots[8, i]), node, cuts])
        print(i, len(openrows), len(cuts), len(pool))
    (here / "maps.xz").write_bytes(
        lzma.compress(json.dumps(out, separators=(",", ":")).encode(), preset=2)
    )


def walk(d, b, node, path, work, opened, parents):
    if node == ["O"]:
        assert b and len(path) == 14 and path not in opened
        opened[path] = b
        return
    if node[0] == "B":
        assert b
        _, u, q, L, R = node
        a, c = branches.children(d, b, u, q)
        if len(path) == 9:
            parents[path] = b
        walk(d, a, L, path + "0", work, opened, parents)
        walk(d, c, R, path + "1", work, opened, parents)
    else:
        proof.visit(d, b, node, work)


def plain(d, b, n, work):
    # The side cut is in fixed record labels. No permutation at a split.
    if n[0] == "B":
        assert b
        _, u, q, L, R = n
        assert type(u) == type(q) == int and 0 <= u < 210 and b[u][0] < q < b[u][1]
        plain(d, d.child(b, u, 1, q), L, work)
        plain(d, d.child(b, u, 0, q), R, work)
    else:
        proof.visit(d, b, n, work)


def prove(i, b, node, cuts, pool):
    d = ta.data[8][0]
    opened = {}
    parents = {}
    walk(d, b, node, "", pool, opened, parents)
    early = len(pool)
    assert opened and parents and all(path[:9] in parents for path in opened)
    parents = {k: q for k, q in parents.items() if any(p[:9] == k for p in opened)}
    hull = ta.hull(d, [(v,) for v in parents.values()])
    assert hull
    H, e = shape(i)
    for t in H:
        if f"C.{t}" in cuts:
            assert t != e and hull[t][0] < limit
            q = d.child(hull, t, 1, limit)
            plain(d, q, cuts.pop(f"C.{t}"), pool)
            for u in opened.values():
                u[t][0] = max(u[t][0], limit)
        elif t != e and hull[t][0] >= limit:
            for u in opened.values():
                u[t][0] = max(u[t][0], limit)
    rows = []
    for path, b in sorted(opened.items()):
        # First use the raw open box on the remaining regular slots, then
        # put in all 53 proved bounds before checking the last one.
        for t in H:
            if t != e and b[t][0] < limit:
                plain(d, d.child(b, t, 1, limit), cuts.pop(f"{path}.{t}"), pool)
        for t in H:
            if t != e:
                b[t][0] = max(b[t][0], limit)
        if b[e][0] < limit:
            plain(d, d.child(b, e, 1, limit), cuts.pop(f"{path}.{e}"), pool)
        b[e][0] = max(b[e][0], limit)
        assert all(l < h for l, h in b) and d.refine(b) and all(b[t][0] >= limit for t in H)
        p = ta.rec[8, i]["to_record"]
        rows.append(dict(index=i, path=path, intervals=[b[slot(p[x], p[y])] for x, y in pairs]))
    assert not cuts
    print(
        "tree comparisons through",
        early,
        "additional comparisons",
        len(pool) - early,
        "open",
        i,
        len(rows),
    )
    return rows


def validate():
    proof.proof.begin()
    proof.high.init()
    roots = st.original()
    pool = []
    out = []
    start = time.monotonic()
    for i, (k, h, node, cuts) in zip(indices, proof.proof.load(here / "maps.xz"), strict=True):
        assert i == k and h == digest(roots[8, i])
        out += prove(i, roots[8, i], node, cuts, pool)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        rep = team.map(proof.price, pool, chunksize=1)
    assert all(v > 0 for v, t, k in rep), [(i, v) for i, (v, t, k) in enumerate(rep) if v <= 0][:12]
    print(
        "PASS 54 products >= .501 on",
        len(out),
        "boxes, checks",
        len(rep),
        sorted(Counter(k for v, t, k in rep).items()),
    )
    print("Minimum excess in trillionths", min(v for v, t, k in rep) * 10**12 // 1)
    print("CPU %.2f wall %.2f" % (sum(t for v, t, k in rep), time.monotonic() - start))
    return out


if __name__ == "__main__":
    if "--pack" in sys.argv:
        archive()
    rows = validate()
    text = json.dumps(rows, separators=(",", ":")) + "\n"
    dest = here / "regions.json"
    if "--save" in sys.argv:
        dest.write_text(text)
    else:
        assert dest.read_text() == text
