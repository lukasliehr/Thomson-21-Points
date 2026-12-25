# The Thomson problem for 21 points

**Global optimality remains open.** The current rigorous energy interval is
\[
 167.6316327601 < E_{\min} < 167.641622399270442 .
\]
The trial solution has a proved local uniqueness region. A different global minimizer must survive the two exterior tests below, the remaining contact restrictions and the force equations.

[**Proof and results**](strict/README.md) · [**31 variables**](strict/FORCES.md) · [**Remaining cases**](strict/live.json) · [**Worldstream replay**](strict/verified.log) · [**Handoff**](HANDOFF.md)

## 16 December 2026

* [Two full exclusions](strict/strict.xz) remove 3/155 and 8/70. The remaining **56 representatives** correspond to 125 labelled assignments. Four representatives can have two crossings. All four have the same [55 genuine convex hull edges](strict/README.md#2-a-common-set-of-55-actual-hull-edges-at-two-crossings) in suitable labels.
* [Force balance at four anchors](strict/FORCES.md) determines the other four points among admissible completions of the retained 17. There are **31 input variables** and 31 scalar force tests. Simultaneous deviations of at most .00076 in the new inputs from the exchange table imply local entry.
* Every noncongruent global minimizer has [aligned distance](strict/README.md#3-quantitative-bounds-for-all-minimizers) between .24499 and .698 from the normalized exchange table in the designated labels.
* [Two new entry certificates](venture/README.md) and [8,030 further comparisons](strict/band-all.log) leave only **15 representatives** when all eight B products are at least .609 and all eight A products are at least .641. All of family 7 and all double crossings are excluded in this region.

## Open exterior

Let \(t_{ij}=Y_i\cdot Y_j\). The orbits B and A have representatives 8–14 and 3–12 respectively. Choose one pivot by [the piecewise linear rule](strict/README.md#two-pivots-with-matching-cutoffs) and keep the 15 relative inequalities in that branch.

| Pivot | Outer | Middle | Extended | Near |
|---|---|---|---|---|
| 8–14 | [.44, .603) | [.603, .609) | [.609, .611) | [.611, .613) |
| 3–12 | [.44, .638) | [.638, .641) | [.641, .643) | [.643, .644) |
| Representatives per branch | 56 | 56 | 15 | 15 |

The [placement list](strict/orbits.json) removes equivalent labellings. These counts describe the unexcluded regions. The existence of any competing minimizer remains undecided. In particular the exterior of case 8, index 0 still needs a proof.

## Verification

From a Worldstream copy with the [balance checkpoint](CHECKPOINT-balance.md) and its compiled tables, run `WORKERS=24 bash strict/replay.sh extension`. The [handoff](HANDOFF.md) includes the rebuild command, earlier replay modes and exact remaining work. The root `replay.sh` covers an older stage.

The earlier [balance proof](flux/README.md), [63-row theorem](joint/README.md), [continuous reduction](CONTINUOUS.md) and [geometric census](ADVANCE.md) supply the preceding steps. [Sources](SOURCES.md) and [the baseline](BASELINE.md) describe their inputs. Independent review of the analytic arguments, the plantri 5.8 enumeration and arithmetic checkers remains necessary.
