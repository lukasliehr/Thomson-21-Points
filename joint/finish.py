"""Verify the additional exclusions and build the final contact chart and exterior cover."""

from geometry import home, tree, active, selection, placement, entry
import sys, json, time
from coupled import verify, topology
from prune.profile_after import profile, check_union
from events import analyze


def output(name, value):
    f = home / name
    text = json.dumps(value, separators=(",", ":")) + "\n"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text, f


def main():
    t0 = time.monotonic()
    initial = json.loads((tree / "coupled/live.json").read_text())["surviving_indices"]
    initial = {(int(j), i) for j, r in initial.items() for i in r}
    assert len(initial) == 88 and initial == set(selection)
    verify.begin()
    done = set()
    for name in ["batch1.xz", "batch2.xz", "batch3.xz"]:
        proved = verify.verify(home / name)
        assert proved <= initial and not done.intersection(proved)
        done.update(proved)
    live = initial - done
    plan = json.loads((home / "basis.json").read_text())
    assert done == set(map(tuple, plan["excluded"]))
    universe = {(int(j), i) for j, r in active.items() for i in range(len(r["changes"]))}
    assert live <= universe and {(3, 0), (7, 0), (8, 0)} <= live
    print(
        "PASS additional exclusions",
        len(done),
        "total",
        len(universe - live),
        "remaining",
        len(live),
    )
    left = profile(universe - live)
    check_union(universe - live)
    output("live.json", left)
    output("completions.json", topology.analyze(left["surviving_indices"]))
    chart = placement("basis.json", 54, live)
    entry(chart)
    output("chart.json", chart)
    output("events.json", analyze(chart))
    energy = json.loads((tree / "coupled/energy.json").read_text())
    rows = {key: [r for r in group if (int(key), r[0]) in live] for key, group in energy.items()}
    assert {(int(j), i) for j, r in rows.items() for i, *_ in r} == live
    output("energy.json", rows)
    for k, r in rows.items():
        w, i, path = min((v, i, p) for i, v, p, n in r)
        print(
            "Case",
            k,
            "strict lower",
            w,
            "weakest index",
            i,
            "path",
            path,
            "leaves",
            sum(q[-1] for q in r),
        )
    print("PASS strict global lower", min(v for group in rows.values() for i, v, p, n in group))
    print("Wall %.2f seconds" % (time.monotonic() - t0))


if __name__ == "__main__":
    main()
