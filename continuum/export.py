"""Recheck the common triangulation edges, quadrilaterals, and face orientations."""

from layout import *
from collections import Counter


def sides(t):
    i, j, k = t
    return [(i, j), (j, k), (k, i)]


def orient(E, root):
    fs = triangles(E)
    assert len(fs) == 38 and root in fs
    dirs = {root: root}
    while len(dirs) < 38:
        n = len(dirs)
        known = set(e for f in dirs.values() for e in sides(f))
        for f in fs:
            if f in dirs:
                continue
            if any(e in known for e in sides(f)):
                dirs[f] = f[::-1]
            elif any((a, b) in known for b, a in sides(f)):
                dirs[f] = f
        assert n < len(dirs)
    assert Counter(e for f in dirs.values() for e in sides(f)) == Counter(
        e for a, b in E for e in ((a, b), (b, a))
    )
    return dirs


def chart(left):
    perm = {int(j): p for j, p in json.loads((here / "labels.json").read_text()).items()}
    assert sorted(perm) == sorted(left) == cases and perm[8] == list(range(21))
    assert all(sorted(p) == list(range(21)) for p in perm.values())
    g = {j: edges_for(j, p) for j, p in perm.items()}
    common = set.intersection(*g.values())
    union = set.union(*g.values())
    fc = triangles(common)
    assert (len(common), len(union), len(fc)) == (52, 62, 28)
    quads = []
    for i, k in sorted(g[8] - common):
        a, b = [t for t in range(21) if all(tuple(sorted((t, z))) in common for z in (i, k))]
        quads.append([(i, k), (a, b)])
    assert len(set(q for pair in quads for q in pair)) == 10
    words = {}
    for j in g:
        w = "".join("1" if v in g[j] else "0" for u, v in quads)
        assert g[j] == common | {quad[int(bit)] for quad, bit in zip(quads, w)}
        words[j] = w
    assert len(set(words.values())) == 9
    missing, depth, r, layers = min(order(fc, t) for t in fc)
    assert not missing and depth == 5
    o = orient(g[8], r)
    for j in g:
        test = orient(g[j], r)
        assert all(o[f] == test[f] for f in fc)
    done = set(r)
    coords = list(combinations(r, 2))
    steps = []
    for i, layer in enumerate(layers):
        for k, f in layer.items():
            [(a, b)] = [e for e in sides(o[f]) if k not in e]
            assert a in done and b in done and k not in done
            steps.append([i + 1, a, b, k])
            coords.extend([tuple(sorted((t, k))) for t in (a, b)])
        done.update(layer)
    assert len(done) == 21 and len(coords) == len(set(coords)) == 39 and set(coords) <= common
    intervals = {j: [left[j][slot(p[i], p[k])] for i, k in pairs] for j, p in perm.items()}
    for j, b in intervals.items():
        assert all(l < h and -(10**6) <= l < h <= 791500 for l, h in b)
        print(
            "Case",
            j,
            "word",
            words[j],
            "required",
            sum(l >= 440000 for l, h in b),
            "undecided",
            sum(l < 440000 < h for l, h in b),
        )
    return dict(
        scale=M,
        permutations=perm,
        root=r,
        steps=steps,
        coordinates=coords,
        remaining_common=sorted(common - set(coords)),
        oriented_faces=[o[f] for f in fc],
        quadrilaterals=quads,
        words=words,
        intervals=intervals,
        envelope=[
            [min(b[t][0] for b in intervals.values()), max(b[t][1] for b in intervals.values())]
            for t in range(210)
        ],
    )


def control(c):
    from flint import arb as A, ctx

    ctx.prec = 448
    sys.path.insert(1, str(tree / "advance/final"))
    import reconstruct as R

    R.chart = c
    X = [None] * 21
    for j, line in zip(
        F["reference_to_record"],
        (tree / "local/reference.txt").read_text().splitlines(),
        strict=True,
    ):
        X[j] = R.norm(list(map(A, map(int, line.split()))))
    Y = R.reconstruct([R.dot(X[i], X[k]) for i, k in c["coordinates"]])
    for (l, h), (i, k) in zip(c["intervals"][8], pairs, strict=True):
        p = R.dot(Y[i], Y[k])
        assert A(l) < M * p < A(h) and abs(p - R.dot(X[i], X[k])) < A("1e-95")
    for i, k, l in c["oriented_faces"]:
        assert R.dot(R.cross(Y[i], Y[k]), Y[l]) > 0
    print(
        "PASS case 8, 39 products, 5 layers, 28 common faces, all 210 products enclosed and reconstructed within 1e-95"
    )


def finalize(left, save=False):
    c = chart(left)
    control(c)
    for name, val in [("open.json", left), ("chart.json", c)]:
        path = here / name
        text = json.dumps(val, separators=(",", ":")) + "\n"
        if save:
            path.write_text(text)
        else:
            assert text == path.read_text()
    print("PASS 25 to 9, 52 common edges, 5 quadrilateral choices")


if __name__ == "__main__":
    from verify import verify
    import kernel

    kernel.init()
    finalize(verify(here / "witness.xz", range(25)), save="--save" in sys.argv)
