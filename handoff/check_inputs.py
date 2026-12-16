"""Read-only consistency check for the handoff. No energy inequalities are tested."""
import argparse
import hashlib
import itertools
import json
import lzma
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions")

ROOT = Path(__file__).resolve().parents[1]
PAIRS = list(itertools.combinations(range(21), 2))
PAIR_INDEX = {pair: j for j, pair in enumerate(PAIRS)}
FAMILY_HASH = "618e865a6a41eef139fd992296f9b0c7746319c78c79273fc214b2790d3cb18f"


def records(path):
    data = (ROOT / path).read_bytes()
    rows = data.splitlines(keepends=True)
    assert len(set(rows)) == len(rows) and all(
        len(r) == 37 and r[0] == 84 and r[-1] == 10 for r in rows
    )
    return rows


def pair_slots(permutation):
    """For each source pair, return its slot in the destination pair array."""
    assert sorted(permutation) == list(range(21))
    return [PAIR_INDEX[tuple(sorted((permutation[i], permutation[j])))] for i, j in PAIRS]


def check():
    final = records("advance/compact/open.g6")
    assert hashlib.sha256(b"".join(final)).hexdigest() == FAMILY_HASH
    assert final == records("advance/difficult/six.g6") + records("advance/difficult/one.g6")
    old = records("push/force/reduced.g6") + records("push/one/bits/open.g6")
    exact = records("hinges/after.g6")
    exact_open = set(records("push/hard/left.g6"))
    assert (len(final), len(set(old)), len(old), len(exact), len(exact_open)) == (25, 145, 145, 36, 9)
    assert exact_open <= set(final) and final[8] == old[28] == exact[14]

    frontier = json.loads((ROOT / "advance/final/frontier.json").read_bytes())
    chart = json.loads((ROOT / "advance/final/chart.json").read_bytes())
    assert frontier["candidate"] == 8 and chart["words"][8] == "00000000"
    assert frontier["scale"] == chart["scale"] == 10**6
    assert len(chart["words"]) == len(set(chart["words"])) == 25
    assert chart["permutations"][8] == list(range(21))
    assert len(chart["coordinates"]) == 39
    assert len(chart["remaining_common"]) == 10
    with lzma.open(ROOT / "push/core/cuts.xz", "rt") as f:
        cuts = json.load(f)
    base = {c["tag"]: c for c in json.loads((ROOT / "push/projector/cuts.json").read_bytes())}
    assert len(cuts) == len(old)
    assert len(frontier["cases"]) == len(chart["permutations"]) == len(final)
    table = ["case25\tword\told145\texact36\tin_exact9\tmax_degree\tweak_allowed\tmarked_allowed\tprojector_tags"]
    boxes = []
    results = []
    for j, row in enumerate(final):
        case = frontier["cases"][j]
        assert case["index"] == j and case["record"].encode() + b"\n" == row
        old_id = old.index(row)
        exact_id = exact.index(row) if row in exact else "-"
        idx = pair_slots(chart["permutations"][j])
        bounds = [case["intervals"][slot] for slot in idx]
        assert all(lo <= hi for lo, hi in bounds) and len(bounds) == 210
        boxes.append(bounds)
        edge_set = set(map(tuple, case["edges"]))
        assert len(edge_set) == 57
        deg = max(sum(i in e for e in edge_set) for i in range(21))
        assert deg == (6 if j < 22 else 7)
        assert cuts[old_id]["family"] == old_id
        tags = []
        for cut in cuts[old_id]["tests"]:
            tag = cut["tag"]
            assert tag in ("P", "Z", "B", "29")
            assert base[tag]["limit"] == cut["limit"] and len(cut["linear"]) == 210
            perm = pair_slots(cut["center_to_record"])
            assert [cut["linear"][i] for i in perm] == base[tag]["linear"]
            tags.append(tag)
        assert tags[:2] == ["P", "Z"]
        word = chart["words"][j]
        fields = [j, word, old_id, exact_id, int(row in exact_open), deg,
                  len(case["weak"]), len(case["marked"]), ",".join(tags)]
        table.append("\t".join(map(str, fields)))
        coords = []
        for uv in chart["coordinates"]:
            slot = PAIR_INDEX[tuple(uv)]
            assert PAIRS[idx[slot]] in edge_set
            coords.append([*uv, *bounds[slot]])
        results.append(dict(case25=j, old145=old_id, exact36=exact_id, word=word,
                            scale=chart["scale"], coordinates_u_v_lo_hi=coords))
    envelope = [[min(lo for lo, hi in column), max(hi for lo, hi in column)]
                for column in zip(*boxes)]
    assert envelope == chart["common_intervals"]
    assert sum(len(c["weak"]) for c in frontier["cases"]) == 474
    assert sum(len(c["marked"]) for c in frontier["cases"]) == 547
    return "\n".join(table) + "\n", results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--case", type=int, choices=range(25), help="print the 39 chart intervals as JSON")
    mode.add_argument("--tsv", action="store_true", help="print the case crosswalk")
    args = parser.parse_args()
    text, cases = check()
    if args.tsv:
        print(text, end="")
    else:
        assert Path(__file__).with_name("cases.tsv").read_text() == text
        if args.case is not None:
            print(json.dumps(cases[args.case], indent=2))
        else:
            print("PASS 25 records, prior IDs, pair permutations, affine weights and 39 input intervals per case")
            print("Candidate 8 = old145 row 28 = exact36 row 14. Global optimality remains open.")
