"""Find a common labelling. The replay verifies the output combinatorially."""

from domain import *

cases = [2, 3, 4, 5, 7, 8, 12, 20, 21]


def edges_for(j, p):
    E = {tuple(e) for e in F["cases"][j]["edges"]}
    return {e for e in pairs if tuple(sorted((p[e[0]], p[e[1]]))) in E}


def triangles(E):
    return [t for t in combinations(range(21), 3) if all(e in E for e in combinations(t, 2))]


def order(faces, r):
    done = set(r)
    layers = []
    while len(done) < 21:
        add = {}
        for f in faces:
            new = set(f) - done
            if len(new) == 1:
                add[next(iter(new))] = f
        if not add:
            break
        layers.append(add)
        done.update(add)
    return 21 - len(done), len(layers), r, layers


def search():
    data = json.loads((tree / "advance/final/options.json").read_text())
    can = sorted(edges_for(8, list(range(21))))
    marks = {0}
    for j in sorted(cases, key=lambda i: len(data[i])):
        marks = {m | int(k) for m in marks for k in data[j] if (m | int(k)).bit_count() <= 6}
    scores = []
    for m in sorted(marks):
        common = {e for u, e in enumerate(can) if not m >> u & 1}
        fc = triangles(common)
        missing, height, r, _ = min(order(fc, t) for t in fc)
        if missing:
            continue
        choice = {}
        for j in cases:
            choice[j] = min(
                (data[j][k] for k in data[j] if int(k) & m == int(k)),
                key=lambda p: -len(edges_for(j, p) & set(can)),
            )
        graph = [edges_for(j, choice[j]) for j in cases]
        assert common <= set.intersection(*graph)
        if common != set.intersection(*graph):
            continue
        n = len(set.union(*graph))
        scores.append((m.bit_count(), n, height, -len(fc), m, choice))
    if not scores:
        print("no traversal")
        return
    k, n, h, a, m, labels = min(scores)
    print(k, n, h, a, m, "deletions", [e for i, e in enumerate(can) if m >> i & 1])
    print(*[sorted(edges_for(j, p) - set(can)) for j, p in labels.items()], sep="\n")
    print(
        "root",
        min(
            order(triangles(set.intersection(*(edges_for(j, p) for j, p in labels.items()))), r)[:3]
            for r in triangles(set.intersection(*(edges_for(j, p) for j, p in labels.items())))
        ),
    )
    Path("labels.json").write_text(json.dumps(labels) + "\n")


if __name__ == "__main__":
    search()
