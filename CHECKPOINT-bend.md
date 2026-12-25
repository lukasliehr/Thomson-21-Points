# The Thomson problem for 21 points

**Global optimality remains open.** The current rigorous energy interval is
\[
 167.6326234701 < E_{\min} < 167.641622399270442 .
\]
The trial solution has a proved local uniqueness region. A different global minimizer must satisfy one of two exterior tests, along with the remaining contact, hull and force restrictions.

[**Latest proof**](bend/README.md) · [**Force comparison**](bend/FORCE.md) · [**Hull theorem**](whole/README.md) · [**Remaining cases**](bend/live.json) · [**Handoff**](HANDOFF-bend.md)

## 17 December 2026

* [Six complete exclusions](bend/README.md#2-six-complete-exclusions) leave **50 representatives** or 114 labelled assignments. At the product cutoff .44 there are at most 58 contacts, with at most one pair of crossing contact arcs. Only one abstract graph remains possible at 58 contacts.
* [The two products at a crossing sum to less than .940](bend/README.md#4-a-bound-on-the-sum-of-the-crossed-products). The larger is below .500 and the smaller below .470. Every pair separated by at most **60 degrees** is a genuine edge of the convex hull.
* In suitable labels [54 prescribed contacts are genuine hull edges](whole/README.md). Every triangulation of the actual hull has one of three abstract types. At 58 contacts at least 55 contacts are genuine hull edges.
* The [31-variable chart](strict/FORCES.md) remains available. A simultaneous tolerance of .00076 around the exchange inputs suffices for entry. The [updated exterior exporter](bend/frontier.py) keeps track of the hull and pivot permutations.

## Remaining exterior

Use the [piecewise linear rule](strict/README.md#two-pivots-with-matching-cutoffs) to move a worst spoke to one of the following representatives. Retain all 15 relative inequalities and the simultaneous conditions of the corresponding band.

| Pivot | Outer | Middle | Extended | Near |
|---|---|---|---|---|
| 8–14 | [.44, .603) | [.603, .609) | [.609, .611) | [.611, .613) |
| 3–12 | [.44, .638) | [.638, .641) | [.641, .643) | [.643, .644) |
| Representatives per branch | 50 | 50 | 15 | 15 |
| Placements per branch after symmetry | 348 | 348 | 96 | 96 |

Survival gives no evidence that a competing configuration exists.
In particular, the assignment containing the proposed optimum, 8/0,
still needs a proof of entry on its remaining exterior.

## Verification

Run `WORKERS=14 bash bend/replay.sh extension` in a Worldstream copy with the [strict checkpoint](CHECKPOINT-strict.md) and its compiled kernels. The [handoff](HANDOFF-bend.md) gives the rebuild command. [Hull verification](whole/verified.log), [force and geometric comparisons](bend/verified.log) and [signed energy verification](bend/energy.log) record the three new stages. The top-level `replay.sh` covers an older stage.

The earlier [balance proof](flux/README.md), [63-row theorem](joint/README.md), [continuous reduction](CONTINUOUS.md) and [geometric census](ADVANCE.md) supply the preceding steps. [Sources](SOURCES.md) and the [baseline](BASELINE.md) describe their inputs. Independent review of the analytic arguments, the plantri 5.8 enumeration and arithmetic checkers remains necessary.
