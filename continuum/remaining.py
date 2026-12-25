"""Recompute the two quadrilaterals, 55 common edges and both reconstruction orders."""

from export import *
import curve


def publish(left, save=False):
    perm = {int(j): p for j, p in json.loads((here / "final_maps.json").read_text()).items()}
    assert sorted(perm) == sorted(left) == [3, 7, 8] and perm[8] == F["reference_to_record"]
    assert all(sorted(p) == list(range(21)) for p in perm.values())
    g = {j: edges_for(j, p) for j, p in perm.items()}
    common = set.intersection(*g.values())
    union = set.union(*g.values())
    fc = triangles(common)
    assert (len(common), len(union), len(fc)) == (55, 59, 34)
    quads = [[(7, 16), (11, 17)], [(16, 20), (17, 19)]]
    words = {8: "00", 3: "10", 7: "11"}
    for j in g:
        assert g[j] == common | {diag[int(z)] for diag, z in zip(quads, words[j])}
    for (i, k), (a, b) in quads:
        assert all(tuple(sorted((u, v))) in common for u in (i, k) for v in (a, b))
    # Primary order. Every parent product is a previous input.
    net = [tuple(f) for f in json.loads((here / "net.json").read_text())]
    r = net[0]
    o = orient(g[8], r)
    for j in g:
        check = orient(g[j], r)
        assert all(o[t] == check[t] for t in fc)
    done = set(r)
    used = list(combinations(r, 2))
    steps = []
    height = dict.fromkeys(r, 0)
    for f in net[1:]:
        assert f in fc
        (k,) = set(f) - done
        ((a, b),) = [s for s in sides(o[f]) if k not in s]
        assert curve.pair(a, b) in used
        height[k] = 1 + max(height[a], height[b])
        steps.append([height[k], a, b, k])
        used += [curve.pair(a, k), curve.pair(b, k)]
        done.add(k)
    curve.setup(curve.paths[0])
    assert len(set(used)) == len(used) == 39 and set(used) == set(curve.E) <= common
    assert len(done) == 21
    # Alternative breadth order. Some base products are reconstructed.
    miss, layers, seed, levels = min(order(fc, t) for t in fc)
    assert not miss and layers == 4
    other = orient(g[8], seed)
    fast = []
    fast_used = list(combinations(seed, 2))
    covered = set(seed)
    for h, level in enumerate(levels):
        for k, f in level.items():
            ((a, b),) = [s for s in sides(other[f]) if k not in s]
            assert a in covered and b in covered and k not in covered
            fast.append([h + 1, a, b, k])
            fast_used.extend([curve.pair(a, k), curve.pair(b, k)])
        covered.update(level)
    assert len(covered) == 21 and len(fast_used) == len(set(fast_used)) == 39
    intervals = {j: [left[j][slot(p[i], p[k])] for i, k in pairs] for j, p in perm.items()}
    for j, pairs_j in intervals.items():
        assert all(l < h and -M <= l < h <= 791500 for l, h in pairs_j)
        print(
            "Case",
            j,
            "word",
            words[j],
            "forced",
            sum(l >= 440000 for l, h in pairs_j),
            "undecided",
            sum(l < 440000 < h for l, h in pairs_j),
        )
    envelope = [
        [min(b[t][0] for b in intervals.values()), max(b[t][1] for b in intervals.values())]
        for t in range(210)
    ]
    data = dict(
        scale=M,
        root=r,
        coordinates=used,
        steps=steps,
        permutations=perm,
        words=words,
        quadrilaterals=quads,
        remaining_common=sorted(common - set(used)),
        oriented_faces=[o[t] for t in fc],
        intervals=intervals,
        envelope=envelope,
        breadth=dict(root=seed, coordinates=fast_used, steps=fast),
    )
    # Here all three cases use the local reference labels directly.
    from flint import arb as A, ctx

    ctx.prec = 448
    sys.path.insert(1, str(tree / "advance/final"))
    import reconstruct as R

    X = [
        R.norm(list(map(A, map(int, r.split()))))
        for r in (tree / "local/reference.txt").read_text().splitlines()
    ]
    for plan in [data, data["breadth"]]:
        R.chart = plan
        Y = R.reconstruct([R.dot(X[i], X[k]) for i, k in plan["coordinates"]])
        for (i, k), (l, h) in zip(pairs, intervals[8], strict=True):
            z = R.dot(Y[i], Y[k])
            assert A(l) < M * z < A(h) and abs(z - R.dot(X[i], X[k])) < A("1e-95")
        orientation = orient(g[8], plan["root"])
        for f in fc:
            i, j, k = orientation[f]
            assert R.dot(R.cross(Y[i], Y[j]), Y[k]) > 0
    payload = json.dumps(data, separators=(",", ":")) + "\n"
    path = here / "remaining.json"
    if save:
        path.write_text(payload)
    else:
        assert path.read_text() == payload
    print(
        "PASS 55 common edges, 34 faces, two diagonal choices, three words. Both plans recover all candidate products to 1e-95."
    )


if __name__ == "__main__":
    from branches import verify
    import kernel

    kernel.init()
    kernel.init_fine()
    publish(verify(here / "center.xz", [3, 7, 8], "cuts"), save="--save" in sys.argv)
