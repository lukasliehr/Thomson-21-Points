"""Verify complete ordinary assignments under the incoming strict hypotheses."""

if __package__:
    from . import law, traverse
else:
    import law, traverse
import sys, json, lzma
from strict import focus
from core.states import ta
from contacts import digest

here = law.here


def collect(key, path=""):
    j, i = key
    for f in [here / "build" / name / f"{j}.{i}" / ("r" + path) for name in ["pass", "lenses"]] + [
        law.tree / f"flux/build/return/{j}.{i}/r{path}"
    ]:
        if f.exists():
            n = json.loads(f.read_text())
            if n[0] == "B" and len(n) == 3:
                n.extend(collect(key, path + c) for c in "01")
            return n
    raise FileNotFoundError((key, path))


def pack(keys, dst):
    roots = focus.st.original()
    data = []
    for j, i in sorted(keys):
        d = ta.data[j][0]
        data.append([j, i, d.row.decode().rstrip(), digest(roots[j, i]), collect((j, i))])
    dst.write_bytes(lzma.compress(json.dumps(data, separators=(",", ":")).encode(), preset=2))


def verify(dst):
    law.begin()
    roots = focus.st.original()
    w = []
    gids = []
    seen = set()
    for j, i, row, h, n in law.proof.load(dst):
        d = ta.data[j][0]
        b = roots[j, i]
        assert type(j) == type(i) == int and (j, i) in focus.live and (j, i) not in seen
        assert ta.rec[j, i]["map_id"] not in [92, 145]
        assert row.encode() + b"\n" == d.row and digest(b) == h
        seen.add((j, i))
        a = len(w)
        law.visit(d, b, n, w)
        assert len(w) > a
        gids.extend([(j, i)] * (len(w) - a))
    traverse.process(w, gids)
    print("PASS complete single-crossing assignments", sorted(seen))
    return seen


if __name__ == "__main__":
    if "--pack" in sys.argv:
        src = here / "build" / f"{sys.argv[2]}.xz"
        pack([tuple(map(int, t.split("."))) for t in sys.argv[2:]], src)
    else:
        src = here / "single.xz"
    selected = verify(src)
    if "--pack" not in sys.argv:
        assert selected == {(3, 4), (7, 2)}
