"""A weaker input suffices for the coverage: the individual intervals of the 50 boxes are not needed.

    python3 -B fourpoint/verify_words.py         integers and rationals only, a few seconds

For a contact word w (six symbols for the pairs 1-5, 0-2, 7-16, 11-17, 16-20, 17-19) let B(w) be the box of all products with
  * every product in the envelope D of certificates/envelope.json,
  * the 54 common pairs at least .44, the 150 pairs that are never contacts at most .44, and the six variable pairs as w says,
  * both products at most .5 if w has both diagonals of a quadrilateral.
The program checks that B(w) is covered by the cells for each of the 28 words of the 50 rows, and it lists for all 64 words whether this holds.
So input (I1) can be replaced by: a minimizer has a labelling with products in B(w) for one of the 28 words.
Every row of certificates/rows.json is contained in B(w) for its word (with the bound .5), so this follows from (I1)."""
import itertools, json, sys
from pathlib import Path
here = Path(__file__).resolve().parent; sys.path.insert(0, str(here))
import verify_cover as vc
if not __debug__:
    raise RuntimeError("Enable assertions")
env = vc.load("envelope.json")["envelope"]; data = vc.load("rows.json"); CUT, HALF = 440000, 500000
word = [tuple(sorted(e)) for c in data["choices"] for e in c]; fixed = [e for e in vc.pairs if e not in word]
always = {e for e in fixed if all(r["intervals"][vc.idx[e]][0] >= CUT for r in data["rows"])}; never = {e for e in fixed if all(r["intervals"][vc.idx[e]][1] <= CUT for r in data["rows"])}
assert len(always) == 54 and len(never) == 150


def box(w):
    b = [list(x) for x in env]
    for e in vc.pairs:
        k = vc.idx[e]
        if e in always or (e in word and w[word.index(e)] == "1"):
            b[k][0] = max(b[k][0], CUT)
        else:
            b[k][1] = min(b[k][1], CUT)
    for a in (0, 2, 4):
        if w[a] == w[a + 1] == "1":
            for e in word[a:a + 2]:
                b[vc.idx[e]][1] = min(b[vc.idx[e]][1], HALF)
    return b


def main():
    for r in data["rows"]:      # the row lies in B(w); the bound .5 at crossings is part of (I1)
        for e, (a, b), (l, h) in zip(vc.pairs, r["intervals"], box(r["contacts"])):
            assert l <= a and (b <= h or (h == HALF and e in word)), (r["case"], r["index"], e)
    words = sorted({r["contacts"] for r in data["rows"]}); every = ["".join(p) for p in itertools.product("01", repeat=6)]
    row = lambda i, w: dict(case=0, index=i, contacts=w, intervals=box(w)); good = {every[int(n.split("/")[1])] for n in vc.main([], [row(i, w) for i, w in enumerate(every)])}
    print("covered: %d of all 64 words; not covered: %s" % (len(good), " ".join(w for w in every if w not in good)))
    chart = {(d["case"], d["index"]): d["contacts"] for d in json.loads((here.parent / "joint/chart.json").read_text())["domains"]}
    print("words of the 63 rows of joint/live.json: %d, all covered: %s" % (len(set(chart.values())), set(chart.values()) <= good))
    assert len(words) == 28 and set(words) <= good
    print("PASS: the boxes B(w) of the 28 contact words of the 50 rows are covered.")


if __name__ == "__main__":
    main()
