"""The boxes of input (I1): recomputes them with core/states.py and compares them with certificates/rows.json.

    python3 -B fourpoint/verify_rows.py            compare the 50 rows (integers only, a few seconds)
    python3 -B fourpoint/verify_rows.py others     test also which of the 13 rows removed after the 63-row stage are covered by the cells anyway

core/states.py computes the boxes of all 63 rows of joint/live.json from joint/chart.json, core/corners.json, necessary/bands.py and the propagation of
continuum/domain.py (see ../PROOF.md, step 7).  bend/live.json lists the 50 rows that are left.  The second form is a remark and not part of the proof."""
import json, sys
from pathlib import Path
here = Path(__file__).resolve().parent; root = here.parent
sys.path[:0] = [str(here), str(root)]
if not __debug__:
    raise RuntimeError("Enable assertions")
from core import states
boxes = states.latest(); chart = json.loads((root / "joint/chart.json").read_text()); live = json.loads((root / "bend/live.json").read_text()); start = json.loads((root / "joint/live.json").read_text())
word = {(d["case"], d["index"]): d["contacts"] for d in chart["domains"]}; assert set(word) == set(boxes) and len(boxes) == 63
have = json.loads((here / "certificates" / "rows.json").read_text())
row = lambda k: dict(case=k[0], index=k[1], contacts=word[k], intervals=[list(map(int, x)) for x in boxes[k]])
keep = [(int(j), i) for j, I in live["surviving_indices"].items() for i in I]; assert len(keep) == len(set(keep)) == 50 and set(keep) <= set(boxes)
assert have["rows"] == [row(k) for k in keep] and have["choices"] == chart["choices"] and have["permutations"] == live["permutations"]
print("PASS: rows.json holds exactly the 50 rows of bend/live.json with the boxes of core/states.py", flush=True)
if "others" in sys.argv[1:]:
    import verify_cover
    rest = sorted(set(boxes) - set(keep)); good = verify_cover.main([], [row(k) for k in rest])
    print("of the %d rows removed after the 63-row stage, the cells cover %d without a bound at crossings: %s" % (len(rest), len(good), " ".join(good)))
