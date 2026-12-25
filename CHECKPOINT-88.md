# The Thomson problem for 21 points

**Global optimality remains open.** The current computer-assisted reduction gives
\[
 167.6280225723 < E_{\min} < 167.641622399270442.
\]
It leaves **88 contact representatives** on three selected triangulations from the original 36,356,611. The candidate \(X_*\) belongs to case 8, index 0. The remaining task is to exclude every noncongruent global minimizer outside the certified local regions.

[**Results and proof dependencies**](COUPLED.md) · [**Resume the search**](HANDOFF.md) · [**Replay on Worldstream**](COUPLED.md#proof-methods-and-replay)

All remaining graphs admit a labelling with the same **51 uncrossed contacts**. They form a 4-connected plane graph with 26 triangles and six quadrilaterals. Its 39 selected products reconstruct the entire tuple. Only ten further pair slots can be contacts. A 52-edge graph common to all current hypotheses is impossible, even permitting a different vertex permutation for each graph.

| Task | Starting point |
|---|---|
| Inspect the fixed contact graph and six diagonal positions | [Common graph theorem](coupled/SKELETON.md) · [All 88 relabelled domains](coupled/skeleton.json) |
| Use the original case and representative IDs | [Surviving indices](coupled/live.json) · [Energy table](coupled/energy.json) · [Alternative product boxes](coupled/domains.json) |
| Check the new exclusions | [Angle and interpolation proof](coupled/README.md) · [Crossing reductions](prune/README.md) · [Power inequalities](prune/RIM.md) |
| Recognize a sufficiently close competitor | [24-product criteria](stability/README.md) · [Exchange proof](extend21/README.md) · [Local solution](local/PROOF.md) |
| Reproduce the work | [Clean replay](coupled/fresh.log) · [Checker](coupled/replay.sh) · [Search notes](coupled/SEARCH.md) |

Use `WORKERS=14 bash coupled/replay.sh new` on Worldstream to verify the increment from the three-family checkpoint. Use `all` in place of `new` for the full chain, including the earlier enumeration. The result depends on the stated geometric arguments, plantri 5.8 and the arithmetic checkers. Independent review is needed.

## Earlier stages

The [390-representative checkpoint](CONTINUOUS.md) and its [handoff](HANDOFF-390.md) describe the incoming domains. [ADVANCE.md](ADVANCE.md) and its [handoff](HANDOFF-25.md) describe the reduction to 25 families. [Sources](SOURCES.md), [the route](ROUTE.md), [the baseline](BASELINE.md) and [the one-day study](N21-DAY.md) record earlier stages. The top-level `replay.sh` alone covers an older study.
