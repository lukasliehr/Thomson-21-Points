"""Verify the second-stage cover of the 59-contact domains."""

if __package__:
    from . import traverse, polar, law
else:
    import traverse, polar, law
import json, lzma, sys
from core.states import ta
from contacts import digest

here = law.here


def collect(key, path=""):
    p = here / "build"
    n = ".".join(map(str, key))
    name = n + "." + path
    for f in [
        *(sorted((p / "finish").glob(name + ".*"))),
        p / "final" / name,
        p / "fine" / name,
        p / "screen" / name,
        p / "hot" / name,
        p / "zone" / n / ("r" + path),
    ]:
        if f.exists() and f.suffix not in [".npz", ".par"]:
            node = json.loads(f.read_text())
            if node[0] == "B" and len(node) == 3:
                node.extend(collect(key, path + c) for c in "01")
            return node
    if "--partial" in sys.argv:
        print("pending", key, path, flush=True)
        return ["O"]
    raise FileNotFoundError((key, path))


def pack(src, ids):
    out = []
    for key in sorted(polar.roots):
        if key[0] not in ids:
            continue
        f = here / "build/hub" / (".".join(map(str, key)))
        b = polar.start(key)
        if f.is_file():
            node = json.loads(f.read_text())
        else:
            b = polar.project(key, b)
            node = collect(key)
        out.append([list(key), digest(b), node])
    if "--partial" not in sys.argv:
        src.write_bytes(lzma.compress(json.dumps(out, separators=(",", ":")).encode(), preset=2))


def visit(key, b, node, work):
    if node[0] == "B":
        assert b
        _, u, q, L, R = node
        assert type(u) == type(q) == int and 0 <= u < 210 and b[u][0] < q < b[u][1]
        for c, n in enumerate([L, R]):
            visit(key, polar.child(key, b, u, q, c), n, work)
    else:
        law.visit(ta.data[key[0]][0], b, node, work, True)


def run(src, ids):
    law.begin()
    keys = [key for key in sorted(polar.roots) if key[0] in ids]
    assert len(keys) == sum(54 if j == 8 else 6 for j in ids)
    work = []
    gids = []
    for key, (tag, h, node) in zip(keys, law.proof.load(src), strict=True):
        assert tuple(tag) == key
        b = polar.start(key)
        if digest(b) != h:
            b = polar.project(key, b)
        assert b and digest(b) == h
        start = len(work)
        visit(key, b, node, work)
        gids.extend([key[:2]] * (len(work) - start))
    traverse.process(work, gids)
    print("PASS", len(keys), "complete 59-contact domains", sorted(set(gids)))


if __name__ == "__main__":
    for j in [int(sys.argv[-1])] if sys.argv[-1] in ["3", "8"] else [3, 8]:
        assert j in [3, 8]
        src = here / f"crown{j}.xz"
        if "--pack" in sys.argv or "--partial" in sys.argv:
            pack(src, [j])
        if "--partial" not in sys.argv:
            run(src, [j])
