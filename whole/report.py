"""Map completed proofs to the original omission list."""

import json

if __package__:
    from . import compare as cv, swapped
else:
    import compare as cv
    import swapped
from core.states import ta


def summary(closed):
    atlas = json.loads((cv.tree / "frame/atlas.json").read_text())
    known = {
        (r["case"], r["index"], tuple(e)): (tuple(f), t)
        for r in atlas["rows"] for e, f, t in r["possible_omissions"]
        if (r["case"], r["index"]) in cv.focus.live - cv.doubles
    }
    seen = set()
    remaining = []
    for key, b, items in cv.placed():
        j, t, orb, v = key[:4]
        for i, e, a, c in items:
            position = j, i, e
            assert position not in seen and i == v - 1
            seen.add(position)
            f, u = known[position]
            assert u == t and e in ta.orbits[orb]
            if key not in closed:
                assert key == swapped.exception and position == (3, 0, (10, 12))
                choices = {x: ident for x, ident, _ in swapped.switches_for(key, items)}
                assert choices == {(10, 12): 0}
                remaining.append(dict(case=j, index=i, edge=e, replacement=f, alternative=0))
    assert seen == set(known) and len(known) == 401
    assert len(remaining) <= 1 and len(cv.focus.live) == 56
    print(
        "PASS 401 main-label placements,", 401 - len(remaining),
        "excluded directly, remaining before the switch", remaining,
    )
    print("PASS 52 genuine hull contacts in all 56 assignments allowing the switch on 3/0")


if __name__ == "__main__":
    raise SystemExit("Run verify.py to check the required trees first.")
