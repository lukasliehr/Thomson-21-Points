"""Writes certificates/rows.json from the 17 December state:   cd Thomson21-bend && python3 -B .../fourpoint/mkrows.py OUT.json
The 50 open rows with their refined intervals (core/states.py), in the labels of joint/chart.json, in millionths."""
import json, sys
sys.path.insert(0, ".")
from core import states
boxes = states.latest(); live = json.load(open("bend/live.json")); chart = json.load(open("joint/chart.json"))
word = {(d["case"], d["index"]): d["contacts"] for d in chart["domains"]}
rows = [dict(case=int(j), index=i, contacts=word[int(j), i], intervals=[list(map(int, x)) for x in boxes[int(j), i]]) for j, I in live["surviving_indices"].items() for i in I]
json.dump(dict(source="17 December state: core/states.py latest() for the rows in bend/live.json, contact words and choices of joint/chart.json, permutations of bend/live.json; written by fourpoint/mkrows.py",
               choices=chart["choices"], permutations=live["permutations"], rows=rows), open(sys.argv[1], "w"), separators=(",", ":"))
