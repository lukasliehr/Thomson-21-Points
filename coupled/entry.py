"""Verify when the two 24-product stopping tests apply in the 51-edge labelling."""

from pathlib import Path
import json, sys
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise SystemExit("enable assertions")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from stability.verify import codec, check16, pairs, star, level, floors, Z, A


def test():
    table = json.load(open(here / "skeleton.json"))
    domains = table["domains"]
    assert len(domains) == 88
    # Inclusion in the intervals of the independently checked certificates.
    for name in ["floors", "uniform"]:
        ct = codec.unpack(here.parent / "stability" / (name + ".xz"))
        raw = {
            e: tuple(check16.as_fraction(ct.pair[e][key]) for key in ("lo", "hi")) for e in pairs
        }
        covered = empty = 0
        for row in domains:
            ok = True
            impossible = False
            for e, (l, h) in zip(pairs, row["intervals"], strict=True):
                a, b = raw[e]
                low = Fraction(l, 10**6)
                high = Fraction(h, 10**6)
                if e in star:
                    if name == "uniform":
                        # Stability/verify.py checks inclusion of the entire .020 interval.
                        impossible |= bool(
                            A(h) / 10**6 < Z[e] - A(".020") or A(l) / 10**6 > Z[e] + A(".020")
                        )
                        continue
                    low = max(low, Fraction(floors[level(e)], 1000))
                    impossible |= low >= high
                ok &= a <= low and high <= b
            assert impossible or ok, (name, row["case"], row["index"])
            if impossible:
                empty += 1
            else:
                covered += 1
        print("PASS", name, "on the new labelling, direct inclusions", covered, "vacuous", empty)


if __name__ == "__main__":
    test()
