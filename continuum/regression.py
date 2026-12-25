"""Small positive and negative controls for the arithmetic and tree interfaces."""

import lzma
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from domain import Domain, here
import branches
import kernel
import verify


def rejected(fn, *args):
    try:
        fn(*args)
    except (AssertionError, ValueError):
        return
    raise AssertionError("malformed witness accepted")


def check():
    d = Domain(8)
    b = branches.open_boxes()[8]
    t = next(i for i in d.edges if b[i][0] < 440000 < b[i][1])
    q = next(i for i in d.opp if b[i][0] < 440000 < b[i][1])
    for p in (t, q):
        low = d.child(b, p, 1, 440000)
        high = d.child(b, p, 0, 440000)
        assert low and high and low[p][1] == high[p][0] == 440000
        for n, m in [(96, 640), (156, 768)]:
            k = n // 3 if p == t else 3 * m // 4
            assert d.ranges(low, n == 156)[p, 1] == k - 1
            assert d.ranges(high, n == 156)[p, 0] == k
    print("PASS .44 split at both resolutions, on a diagonal and an omitted pair")
    rejected(branches.children, d, b, t, b[t][0])
    rejected(branches.descend, d, b, ["E"], [])
    rejected(branches.descend, d, b, ["L", 4001, [1] * 1391], [])
    rejected(branches.descend, d, b, ["L", 100, [0] * 1390], [])
    rejected(d.score, b, np.zeros(1391, "<i4"))
    # A positive energy scale with no other terms is a valid but insufficient comparison.
    x = np.zeros(1391, "<i4")
    x[991] = 2**24
    assert d.score(b, x) < 0
    x[1106] = -1
    rejected(d.score, b, x)
    print(
        "PASS malformed splits, false emptiness, cap, length, energy scale and multiplier sign controls"
    )
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "proof.xz"
        # Singleton prefix, truncated vector, extra byte and wrong graph.
        for raw in (
            d.row + (1).to_bytes(4, "little") + b"Z",
            d.row + bytes(5),
            Domain(3).row + bytes(4),
        ):
            path.write_bytes(lzma.compress(raw))
            rejected(verify.verify, path, [8])
    print("PASS rejection of truncated, overlong and mislabelled streams")


if __name__ == "__main__":
    kernel.init()
    kernel.init_fine()
    check()
