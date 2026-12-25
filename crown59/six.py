"""Reprice the six intersections, retaining a rational lower endpoint for each."""

from pathlib import Path
from fractions import Fraction
import json
import lzma
import math
import sys

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import tasks
from coupled import scalar


def check():
    rows = json.loads((here / "intersections.json").read_text())["rows"]
    v = json.loads(lzma.decompress((here / "six.xz").read_bytes()))
    assert len(rows) == len(v) == 6
    U = Fraction("167.6416224")
    scalar.init()
    floor = U
    for row, w in zip(rows, v, strict=True):
        assert len(w) == 1391
        z, _ = scalar.verify(tasks.data[3][0], row["record_intervals"], w, 9, 3e-7)
        assert math.isfinite(z)
        q = Fraction.from_float(z)
        assert q > -Fraction(".005678")
        floor = min(floor, U+q)
        print("PASS", row["ids"], "lower excess in trillionths", q*10**12//1)
    print("PASS conditional lower endpoint in trillionths", floor*10**12//1)
    print("Signed comparisons do not exclude these domains.")


if __name__ == "__main__":
    check()
