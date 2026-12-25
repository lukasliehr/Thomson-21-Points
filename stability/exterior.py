"""Refine a whole-family box on one branch of the verified exterior cover."""
from pathlib import Path
import json
from itertools import combinations

root = Path(__file__).resolve().parent
data = json.loads((root / "branches.json").read_text())
intervals = json.loads((root.parent / "continuum/remaining.json").read_text())["intervals"]
slot = {p:k for k,p in enumerate(combinations(range(21),2))}


def branch(case, index, box=None):
    """Use reference-order, half-open intervals in millionths. None denotes contradiction."""
    d = data[str(case)]
    source = intervals[str(case)]
    if box is None:
        box = source
    if len(box) != 210 or not 0 <= index < len(d["coarse"]):
        raise ValueError("box or branch index out of range")
    b = [[max(l,p),min(u,q)] for (l,u),(p,q) in zip(source,box,strict=True)]
    i,j,v = d["coarse"][index]
    k = slot[i,j]
    b[k][1] = min(b[k][1],v)
    for a,c,r in d["combined"]:
        h = slot[a,c]
        # t_h >= t_k + (r-v) in the chosen branch
        b[h][0] = max(b[h][0],b[k][0]+r-v)
        b[k][1] = min(b[k][1],b[h][1]+v-r)
    return b if all(l<u for l,u in b) else None


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case",type=int,choices=[3,7,8])
    parser.add_argument("index",type=int)
    args = parser.parse_args()
    print(json.dumps(branch(args.case,args.index)))
