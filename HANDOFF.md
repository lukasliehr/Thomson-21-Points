# Resume the 21-point proof

**17 December 2026. Global optimality remains open.** Read the
[current theorem](bend/README.md), [tangential-force comparison](bend/FORCE.md),
[actual hull proof](whole/README.md) and [31-variable reduction](strict/FORCES.md).
The [previous handoff](HANDOFF-strict.md) explains the preceding 56 rows,
initial local entry tests and mixed-coordinate search.

The current interval is
\[
 167.6326234701 < E_{\min} < 167.641622399270442 .
\]
This follows from 9,062 signed comparisons and the earlier trial value.
The weakest certificate is now in 8/19. A negative signed bound is
inconclusive about the existence of configurations in that domain.

## Open target

Prove impossibility of a noncongruent global minimizer outside the
proved uniqueness regions. The [live list](bend/live.json) contains
50 representatives and 114 labelled assignments from the
[original 390](continuum/open_patterns.json). All six new exclusions
are complete, namely 8/71, 8/72, 3/77, 8/23, 3/4 and 7/2.
No two crossing pairs can occur. The contact graph has 54 to 58
edges at product cutoff .44. The case containing the optimum, 8/0,
cannot be discarded by trying to prove its whole domain has energy
above the trial ceiling.

**58 contacts.** Only map 55 remains, in 3/10 and 8/2. Their
degree-five vertices induce paths of sizes 1, 4 and 5. Both have
one crossing. In every crossing on the full live list the selected
larger product \(p\) and its opposite \(q\) satisfy
\[
 .44\le q\le p<.500,\qquad q<.470,\qquad p+q<.940 .
\]
Keep the [additional quadratic condition](bend/README.md#4-a-bound-on-the-sum-of-the-crossed-products)
on the four rim products. In particular every pair separated by
at most \(60^\circ\) must be a genuine hull edge.

The [discovery notes](bend/SEARCH.md) give the Worldstream restart
commands for both 58-contact assignments. A dedicated optional
archive `Thomson21-bend-search.tar.xz` preserves the incomplete
trees and numerical states. The [3,004 checked comparisons](bend/resume58.log)
leave [251 and 475 subdomains](bend/open58.xz) respectively. The
[optional manifest](BEND-RESTART.sha256) covers the partial verifier
and output. Do not mix these with a different
subdivision in the same scratch directory. The remaining queue is
not an estimate of computation time. Even complete exclusions of
those two assignments would leave the 48 representatives with at
most 57 contacts.

## Order of the labels

1. Choose the [joint chart](joint/chart.json) for the exact assignment.
   All 52 fixed pairs of \(C\) can be required to be genuine hull
   edges. In 3/0 alone an initial automorphism of the whole assignment
   may be needed. It is `exchange_3_0` in [ring.json](whole/ring.json).
   If 10–12 is missing from some hull triangulation, use this exchange
   and reapply the universal bounds to the relabelled assignment.
2. There are also two adjacent genuine contacts on the four-cycle
   \(6,7,16,20\). Thus in suitable labels the hull contains all 54
   edges of \(H=C\cup\{6\text{–}7,6\text{–}20\}\). For 3/10 and 8/2
   we additionally proved that 1–5 in the main labels is genuine.
   This gives at least 55 genuine contacts for these two rows.
3. For the exterior pivot, start with the \(C\)-intact labels of
   step 1. This choice may differ from the placement in step 2.
   Always retain the entire box, the selected triangulation \(T\),
   the pair and force restrictions and the [ring disjunction](whole/ring.json)
   with their permutations. The actual hull and the selected \(T\)
   can use different diagonals.

## Two exterior tests

Let \(b,a\) be the minima on the two eight-element orbits B and A
of 8–14 and 3–12 respectively. Use the increasing linear interpolant
\(F\) of
\[
 (.44,.536125),(.603,.638),(.609,.641),(.611,.643),(.613,.644)
\]
extended linearly past the end knots. When \(a\ge F(b)\), choose a
smallest B product and move it to 8–14. Otherwise move a smallest A
product to 3–12. Ties are allowed. Keep the 15 affine inequalities.

| Branch | Outer | Middle | Extended | Near |
|---|---|---|---|---|
| 0, 8–14 | [.44, .603) | [.603, .609) | [.609, .611) | [.611, .613) |
| 1, 3–12 | [.44, .638) | [.638, .641) | [.641, .643) | [.643, .644) |
| Representatives per branch | 50 | 50 | 15 | 15 |
| Placements per branch | 348 | 348 | 96 | 96 |

In the two narrower bands at least one product on 0–15, 1–14, 2–13
or 5–12 is below .559. In the near band, also impose a product
below .550 on that same orbit or below .580 on one of 6–15, 7–12,
13–16 and 14–20. The [signed totals and simultaneous center](venture/README.md),
[both link conditions](radii/README.md), [diagonal counts](necessary/README.md)
and [other entry tests](gate/README.md) apply with their own
labelling rules. The two alternative [symmetry reductions](strict/README.md#removing-equivalent-placements)
cannot be imposed independently on the same tuple.

## Query and reconstruction

All surviving subdomain indices in the main export are 0. Use a
row `(family,index,0,permutation)` from `placements` in
[bend/live.json](bend/live.json). Run on Worldstream with the
existing Python environment.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B bend/frontier.py 0 --case 3 10 --band outer
python3 -B bend/frontier.py 1 --case 8 2 --band middle
python3 -B bend/frontier.py 1 --case 8 0 --permutation 2 --band near
~~~

Without a case the output is a relaxed envelope. In an exact case
a `null` result leaves no compatible projection. The product bounds
are in millionths and the upper endpoint is strict. A row
`[i,j,u,v,c]` in `inequalities` means
\(u(10^6t_{ij})-v(10^6t_e)\ge c\) for the pivot \(e\).

* `genuine_hull_edges` holds for all retained options in this placement.
  In addition, keep one whole entry of `ring_options`.
  `hull_to_event[i]` is the event label of vertex \(i\) of \(H\).
  The `genuine` field lists the ring edges of the option. Each
  omitted ring edge has the [side and sum restrictions](whole/README.md)
  including the indicated replacing pair and four sides.
* `crossing` carries both products, the strict upper sum in millionths
  and all four sides. The individual ceilings have already been applied.
  Every `any_below` list is a disjunction, and a separate
  `additional_any_below` must also hold when present.
* `input31_bounds` uses event labels directly. The first 21 variables
  are contact products. The final ten are planar coordinates on five
  disks. These bounds enclose the disks. The uniform .00076 tolerance
  about the exchange inputs implies entry. For the alternative 33-product
  recovery use `force33_to_event` and `force33_intervals` and its own
  .00070 tolerance.

~~~python
from flint import arb, ctx
from bend import frontier
from strict import inverse

ctx.prec = 256
row = frontier.query(1, "near", (8, 0, 0, 2))
plan = inverse.chart()
values = [arb(a).union(arb(b))/10**6 for a,b in row["input31_bounds"]]
Y = inverse.recover(plan, values)
excluded = any(v > 0 or v < 0 for v in inverse.residuals(plan, Y))
~~~

Every admissible completion lies in the returned enclosures.
An interval torque residual omitting zero excludes a box. A broad
box can give the entire unit range for some coordinates. The original
210 product restrictions still apply.

## Worldstream replay

Run compilation only on Worldstream, in a project-specific scratch
directory. Keep assertions enabled. From the local project root
the following uses the verified strict result and rebuilds the
necessary tables and libraries.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=14 bash bend/replay.sh rebuild"
~~~

| Mode for `bend/replay.sh` | Starting point |
|---|---|
| `extension` | Verified strict result and compiled kernels. Run all the latest checks, including the actual hull and quantitative lower bound. |
| `essential` | Same inputs. Omit the optional signed energy improvement. |
| `pricing` | Verified strict and whole results, with the strict kernels. Check the exclusions, crossed products, polar edge and remaining placements. |
| `energy` | Verified exclusions and earlier kernels. Only the signed energy improvement. |
| `rebuild` | Verified strict result. Reconstruct the prior tables and libraries as well. |
| `new` or `cached` | Repeat reductions since the earlier 390-row checkpoint, with tables rebuilt or cached respectively. |
| `previous` | Recheck the local and continuous stages from the earlier 25-family reduction. |
| `all` | Include plantri 5.8 and the earlier stages. |

The logs of [whole](whole/verified.log), [the new comparisons](bend/verified.log)
and [the quantitative improvement](bend/energy.log) cover separate
runs on verified inputs. They exclude the earlier census, optional
partial searches and numerical discovery. The manifests are
[whole/checksums.sha256](whole/checksums.sha256), [BEND.sha256](BEND.sha256)
and [BEND-ENERGY.sha256](BEND-ENERGY.sha256).

The full archive contains the previous stages. The smaller
`Thomson21-bend-delta.tar.xz` extracts in the project root of the
strict archive. It adds `whole/`, `bend/`, the new manifests,
the previous checkpoint notes, and this handoff as `BEND.md`.
The previous top-level README and handoff remain in place on that
upgrade. The optional search archive is separate.
