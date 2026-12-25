"""Conservative interval tests in common reference order. Inputs are in millionths."""
from itertools import combinations
from pathlib import Path
import json

root = Path(__file__).resolve().parent
pairs = list(combinations(range(21), 2))
scale = 10**12
chart = json.loads((root.parent / "continuum/remaining.json").read_text())
criteria = json.loads((root / "criteria.json").read_text())


def scores(box):
    """Return all sufficient tests. The energy ceiling and product cap are prerequisites."""
    if len(box) != 210 or any(
        not (type(lo) is type(hi) is int and -10**6 <= lo <= hi <= 10**6)
        for lo, hi in box
    ):
        raise ValueError("use 210 ordered endpoint pairs in millionths")
    in_chart = all(
        a <= lo and hi <= b for [a, b], [lo, hi] in zip(chart["envelope"], box, strict=True)
    )
    found = []
    error = []
    minimum = []
    for group in criteria["groups"]:
        block = []
        low = []
        for i,j,z in group:
            lo,hi = box[pairs.index((i,j))]
            # One unit covers rounding of the Z product.
            block.append(max(z-lo*10**6,hi*10**6-z)+1)
            low.append(lo)
        error.append(block)
        minimum.append(min(low))
    if sum(u*u for block in error for u in block) * 10**5 <= 1130 * scale**2:
        found.append("aggregate")
    if in_chart and all(not w or low>=w*1000 for w,low in zip(criteria["floors"],minimum,strict=True)):
        found.append("floors")
    for tag,width in criteria["widths"].items():
        if 0 in width and not in_chart:
            continue
        if all(
            not w or max(block) <= w*10**9
            for w, block in zip(width, error, strict=True)
        ):
            found.append(tag)
    return found


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("box", type=Path)
    print(scores(json.loads(parser.parse_args().box.read_text())))
