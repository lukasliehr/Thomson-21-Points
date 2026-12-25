# The 21-point Thomson problem

**Global optimality is open.** The computer-assisted reduction covers all 36,356,611 initial triangulations and leaves **25 completion families**. The next task is to bound the continuous configurations in those families. The candidate is **case 8** in the current zero-based list.

[**Continue from the handoff**](HANDOFF.md) · [Mathematical result](ADVANCE.md) · [Replay instructions](advance/README.md) · [Case index](handoff/cases.tsv)

## Where to start

| Goal | Start here |
|---|---|
| Resume the proof search | [Handoff](HANDOFF.md) and [the common reconstruction](advance/final/README.md) |
| Load the remaining cases | [25 graphs](advance/compact/open.g6), [domains](advance/final/frontier.json), [39 coordinates](advance/final/chart.json) |
| Understand the discrete reduction | [Degree and face inequality](advance/degrees/PROOF.md), [completion theorem](cover/COMPLETION.md), [contact and pentagon exclusions](advance/change/README.md) |
| Check a possible terminal region | [Local minimum](local/PROOF.md), [larger local comparison](push/stationary/README.md), [entry certificates](push/entry/README.md) |
| Reproduce the reduction | [Standalone archive](Thomson21-frontier.tar.xz), [checksum list](FRONTIER.sha256), [measured stage times](advance/logs/times.tsv) |

The result depends on the geometric arguments and the bundled plantri 5.8 enumeration. The timed Worldstream stages total **32 min 27 s** for the reduction to 25 families. This excludes the unsolved continuous search. An independent mathematical review is still needed.

## Check the checkout

From the repository root, this command uses the Python standard library to check the case IDs, permutations, coordinate bounds and stored affine weights.

```bash
python3 -B handoff/check_inputs.py
```

On Worldstream, run `bash handoff/smoke.sh` for the checksums, domain exports and candidate reconstruction. The current full reduction uses `bash advance/replay.sh`. The top-level `replay.sh` covers an earlier stage. Keep all compilation on Worldstream.

## Project history

[Sources](SOURCES.md) identifies the prior N=15, 16 and 18 proofs. [ROUTE.md](ROUTE.md), [the baseline](BASELINE.md) and [N21-DAY.md](N21-DAY.md) record earlier stages. Their open counts and runtime forecasts are historical. The two older distribution archives preserve those snapshots. Use [ADVANCE.md](ADVANCE.md) for the current result.
