# The Thomson problem for 21 points

**Global optimality remains open.** The current certified interval is
\[
 167.6300139608 < E_{\min} < 167.641622399270442 .
\]
The candidate has a proved local uniqueness region. A different global minimizer must satisfy one of two exterior tests, together with the remaining contact and stationarity restrictions.

[**Result and proof**](flux/README.md) · [**33-product recovery**](flux/RECOVERY.md) · [**Remaining cases**](flux/live.json) · [**Worldstream replay**](flux/verified.log) · [**Handoff**](HANDOFF.md)

## Latest reductions

* [Five strict exclusions](flux/excluded.xz) leave **58 contact representatives** or 129 labelled assignments. Only one abstract contact graph with 59 contacts remains possible. Six assignments still allow two crossing pairs.
* [Three force equations](flux/RECOVERY.md) at retained vertices recover the three omitted points uniquely among admissible completions. A common list of **33 contact products** determines the tuple up to an orthogonal transformation. The remaining force test has 33 scalar equations.
* [At least 51 of the 52 fixed contacts](frame/README.md) are genuine convex hull edges. [All 52 are hull edges](flux/README.md#3-all-52-hull-edges-in-a-wider-band) in the near and middle bands below.
* [The two additional entry certificates](radii/README.md) force a second low spoke in the near bands. There are also signed restrictions from both endpoints and the four six-cycles.

## Remaining exterior tests

Here \(t_{ij}=Y_i\cdot Y_j\). After choosing the largest normalized shortfall and moving it to a representative, retain the [15 relative inequalities and individual conditions](flux/front.py).

| Branch | Necessary interval | All 52 hull edges when | Near band when |
|---|---|---|---|
| 0 | \(.44\le t_{8,14}<.619\) | \(t_{8,14}\ge .603\) | \(t_{8,14}\ge .611\) |
| 1 | \(.44\le t_{3,12}<.648\) | \(t_{3,12}\ge .638\) | \(t_{3,12}\ge .643\) |

In a near band one of 0–15, 1–14, 2–13 and 5–12 has product below .559. If all four are at least .550, one of 6–15, 7–12, 13–16 and 14–20 has product below .580. The [full conditions](flux/README.md#4-two-remaining-events) remain to be excluded, including the exterior part of case 8, index 0.

## Replay and provenance

Use `WORKERS=11 bash flux/replay.sh extension` in a Worldstream copy with the previously verified tables. Use `rebuild` to recreate the tables from the [wheels checkpoint](CHECKPOINT-wheels.md). See [the handoff](HANDOFF.md) for all modes.

The earlier [63-row theorem](joint/README.md), [coupled comparisons](coupled/README.md), [continuous reduction](CONTINUOUS.md) and [geometric census](ADVANCE.md) supply the preceding steps. [Sources](SOURCES.md) and [the baseline](BASELINE.md) describe their inputs. Independent review of the analytic arguments, the plantri 5.8 enumeration and arithmetic checkers is still needed. The top-level `replay.sh` alone covers an older stage.
