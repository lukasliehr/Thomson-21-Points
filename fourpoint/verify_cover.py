"""Every open representative of the 17 December state is covered by the cells of certificates/cells.json (exact arithmetic on interval endpoints).

    python3 -B verify_cover.py [names of the cells that may be used]

certificates/rows.json holds the 50 open representatives: a row is a box of 210 intervals in the labels of the joint chart, with a contact word for
the six pairs 1-5, 0-2, 7-16, 11-17, 16-20, 17-19 (mkrows.py writes this file from the 17 December state).  The script checks that
  * D is invariant under the eight relabellings and contains every row,
  * the contact words agree with the intervals (contact: product >= .44),
  * every row is covered by images of cells under the eight relabellings.  If two crossing pairs are both contacts, both products are below .5
    (17 December state, bend/README.md, section 1) and the row is restricted accordingly.
A box is covered if it lies in one image of a cell.  Otherwise it is cut at a face of an image and both parts are treated in the same way.
A cell says something about tuples in D only, which is why the rows have to lie in D.  The cells themselves are proved by verify_cells.py."""
import json, sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
here = Path(__file__).resolve().parent
pairs = list(combinations(range(21), 2))
idx = {p: i for i, p in enumerate(pairs)}
if not __debug__:
    raise RuntimeError("Enable assertions")
load = lambda name: json.loads((here / "certificates" / name).read_text())


def relabel(box, p):
    return {tuple(sorted((p[i], p[j]))): v for (i, j), v in box.items()}


def main(only, extra=None):
    """extra: other rows to test instead of the 50 (verify_rows.py); the bound .5 at crossings is proved for the 50 rows only and not used for them"""
    env = [(Q(a, 10**6), Q(b, 10**6)) for a, b in load("envelope.json")["envelope"]]
    data = load("rows.json"); perms = data["permutations"]; cells = load("cells.json")
    unknown = set(only) - {c["name"] for c in cells}
    if unknown:
        raise SystemExit("FAIL: unknown cell names " + ", ".join(sorted(unknown)))
    assert len(env) == 210 and len(perms) == 8 and len({tuple(p) for p in perms}) == 8
    for p in perms:      # the envelope is invariant
        assert sorted(p) == list(range(21)) and all(env[idx[tuple(sorted((p[i], p[j])))]] == env[idx[i, j]] for i, j in pairs)
    images = []
    for c in cells:
        if only and c["name"] not in only:
            continue
        box = {tuple(sorted(map(int, k.split(",")))): (Q(a), Q(b)) for k, (a, b) in c["box"].items()}
        full = {}      # the box of a cell is meant for all its permutations
        for p in c["permutations"]:
            for e, (a, b) in relabel(box, p).items():
                x = full.get(e, (Q(-1), Q(1))); full[e] = (max(x[0], a), min(x[1], b))
        for p in perms:
            im = relabel(full, p)
            if (c["name"], im) not in images:
                images.append((c["name"], im))
    word = [tuple(e) for c in data["choices"] for e in c]
    assert word == [(1, 5), (0, 2), (7, 16), (11, 17), (16, 20), (17, 19)]
    cut = Q(44, 100); used = {}; bad = 0; seen = set()
    for d in (data["rows"] if extra is None else extra):
        name = "%d/%d" % (d["case"], d["index"]); assert name not in seen and len(d["intervals"]) == 210; seen.add(name)
        box = {e: (Q(a, 10**6), Q(b, 10**6)) for e, (a, b) in zip(pairs, d["intervals"])}
        assert all(env[k][0] <= box[e][0] < box[e][1] <= env[k][1] for k, e in enumerate(pairs)), ("not in D", name)
        contact = dict(zip(word, d["contacts"]))
        for e, w in contact.items():
            assert (box[e][0] >= cut) if w == "1" else (w == "0" and box[e][1] <= cut), (name, e)
        for e, f in (word[0:2], word[2:4], word[4:6]):
            if contact[e] == contact[f] == "1" and extra is None:
                for x in (e, f):
                    box[x] = (box[x][0], min(box[x][1], Q(1, 2)))
        names = set()

        def covered(b, depth=0):
            if any(l > h for l, h in b.values()):
                return True
            best = None
            for nm, im in images:
                out = [(e, l, h) for e, (l, h) in im.items() if b[e][0] < l or b[e][1] > h]
                if not out:
                    names.add(nm); return True
                if all(b[e][0] < h and b[e][1] > l for e, l, h in out) and (best is None or len(out) < len(best)):
                    best = out
            if best is None or depth > 14:
                return False
            e, l, h = best[0]; c = l if b[e][0] < l else h
            return all(covered({**b, e: part}, depth + 1) for part in ((b[e][0], c), (c, b[e][1])))
        ok = covered(box); bad += not ok
        used.setdefault(" + ".join(sorted(names)) if ok else "OPEN", []).append(name)
    for k, v in sorted(used.items()):
        print(k, ":", len(v), " ".join(v))
    if extra is not None:
        return sorted(n for k, v in used.items() if k != "OPEN" for n in v)
    assert len(seen) == 50
    if bad:
        print("NOT YET: %d of 50 representatives are not covered." % bad); raise SystemExit(1)
    print("PASS: all 50 open representatives are covered.")


if __name__ == "__main__":
    main(sys.argv[1:])
