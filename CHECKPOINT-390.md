# The Thomson problem for 21 points

**Global optimality remains open.** The computer-assisted reduction now leaves **three completion families** out of 36,356,611. They are rows **3, 7 and 8** in the [25-case file](advance/compact/open.g6). The isolated candidate is in case 8.

The new comparisons exclude 22 of the previous 25 families. The three remaining triangulations share 55 edges and differ only in two diagonal choices. The possible contact assignments reduce to 390 representatives. Any minimizing contact graph has degrees four through six and at most two crossings. Erasing both diagonals of each crossing leaves a 4-connected map.

[**Result and proof dependencies**](CONTINUOUS.md) · [**Continue the search**](HANDOFF.md) · [**Replay**](CONTINUOUS.md#replay)

| Need | File |
|---|---|
| Mathematical reduction and integer checks | [Continuous proof](continuum/PROOF.md) and [additional tree proofs](dual21/README.md) |
| The remaining search domains | [Common coordinates](continuum/remaining.json), [contact representatives](continuum/open_patterns.json), [plane maps](continuum/maps.json) |
| Contact and crossing implications | [Assignment proof](continuum/CONTACTS.md) and [profile](continuum/profile.log) |
| Local certificates | [Isolated stationary solution](local/PROOF.md), [two-copy theorem](push/stationary/README.md), [larger local bounds](extend21/README.md), [39-input test](continuum/CURVE.md) |
| Execution records | [Continuous replay](continuum/replay.log), [local replay](continuum/local.log), [previous census](advance/logs/times.tsv) |

The [checked energy interval](CONTINUOUS.md#global-energy-interval) is
\[
 167.6201313368 < E_{\min} < 167.641622399270442.
\]
The trial energy begins with **167.64162239927044100739158934228963**. The remaining obligation is to exclude the exterior of the certified local regions in every live case, including configurations in case 8. The local proof alone does not determine the global minimum. The result relies on the stated geometric lemmas, plantri 5.8 and the arithmetic checkers. It still needs independent review.

## History

[ADVANCE.md](ADVANCE.md) proves the incoming reduction to 25 families. Its [handoff](HANDOFF-25.md), [checkpoint](CHECKPOINT-25.md), original archives and manifests describe that earlier result. [Sources](SOURCES.md), [the route](ROUTE.md), [the baseline](BASELINE.md) and [the one-day study](N21-DAY.md) record previous stages. The top-level `replay.sh` alone covers an older study. Use [the intermediate instructions](CONTINUOUS.md#replay) for the full chain of reductions. From a fresh Worldstream copy, run `bash check21.sh new` for the incremental proof or `bash check21.sh all` to include the earlier census. Keep all compilation on Worldstream.
