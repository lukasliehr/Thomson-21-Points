"""Reprice a terminal of the current bound. Leave all distributed witnesses untouched."""

import argparse, json, lzma
from fractions import Fraction
import numpy as np
from models import data, here, fit, init, config, template, start, warm
from probe import pack
import scalar, branches, kernel
from contacts import exact, digest
from floorfit import restore
import balance


def load(j, i, key):
    energy = json.loads((here / "energy.json").read_text())
    rows = [
        (v, int(k), idx, p)
        for k, group in energy.items()
        for idx, v, p, _ in group
        if (j is None or j == int(k)) and (i is None or i == idx)
    ]
    value, j, i, path = min(rows)
    if key is not None:
        path = key
    with lzma.open(here / "signed.xz") as src:
        (head,) = ([h, k, s, r, a, n] for h, k, s, r, a, n in json.load(src) if (h, k) == (j, i))
    j, i, S, record, h, node = head
    d, b, keys = data[j]
    assert record.encode() + b"\n" == d.row and digest(b) == h
    c = exact(d, b, S)
    for bit in path:
        assert bit in "01" and node[0] == "B"
        c = branches.children(d, c, node[1], node[2])[int(bit)]
        node = node[3 + int(bit)]
    assert node[0] in ("L", "H", "Q") and c
    return j, i, path, d, c, node


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, nargs="?", choices=[3, 7, 8])
    parser.add_argument("index", type=int, nargs="?")
    parser.add_argument("--path")
    parser.add_argument("--angular", action="store_true")
    args = parser.parse_args()
    j, i, path, d, b, leaf = load(args.case, args.index, args.path)
    if args.angular:
        kernel.init()
        kernel.init_fine()
        scalar.init()
        init()
    else:
        balance.setup()
    if leaf[0] == "Q":
        _, dep, tol, vec = leaf
        val = Fraction.from_float(scalar.verify(d, b, vec, dep, tol)[0])
        x = np.array(vec[:1391]) / 2**34
    else:
        _, cap, vec = leaf
        val = Fraction(d.score(b, np.array(vec, "i4"), cap, leaf[0] == "H"), vec[991] * 2**28)
        x = restore(vec)
    print("Original representative", j, i, "leaf", path, "signed lower", float(val), flush=True)
    if args.angular:
        tau = template(j)[d.edges]
        config(j, tau, [16, 9, 3, 7], True)
        y, r = warm(j, start(x), b, (0, 0, 500, 680, 200))
        v = pack(j, tau, y)
    else:
        y, r = fit.optimize(j, x, b, (0, 0, 370, 500, 320))
        options = balance.opts(d, b, balance.spread(4))
        print("Suggested splits in original record", [(t, q) for _, t, q in options[:5]])
        v = pack(j, None, y)
    print("Sample estimate", float(r[0]))
    score, _ = scalar.verify(d, b, v, 8, 2.0e-7)
    print("Adaptive lower for this leaf", score)
    if score > val:
        f = here / "build" / f"proposal-{j}-{i}-{path}.json"
        f.write_text(json.dumps(["Q", 8, 2.0e-7, v], separators=(",", ":")))
        print("Saved a proposed replacement in", f.name)


if __name__ == "__main__":
    main()
