# Resume the 21-point proof

**16 December 2026. Global optimality remains open.** Read the
[current theorem](strict/README.md), the [31-variable reduction](strict/FORCES.md)
and the [verified Worldstream log](strict/verified.log).
The current interval is
\(167.6316327601<E_{\min}<167.641622399270442\).
The [previous handoff](HANDOFF-balance.md) explains the 58-assignment
proof and the older 33-contact chart.

## Remaining objective

Exclude a noncongruent global minimizer outside the verified entry
regions. The [live list](strict/live.json) contains 56 representatives
and 125 labelled assignments, in the original numbering of
[the 390 assignments](continuum/open_patterns.json). The latest full
exclusions are 3/155 and 8/70. Case 8/0 includes the candidate, so the
goal there must distinguish local entry from a competing solution.

In the main labels let \(b,a\) be the minima on the two eight-element
orbits of 8–14 and 3–12 respectively. Use the increasing linear
interpolant \(F\) of
\[
 (.44,.536125),(.603,.638),(.609,.641),(.611,.643),(.613,.644)
\]
and extend the first and last segments past their endpoints. When
\(a\ge F(b)\), choose a smallest B product and move it to 8–14.
Otherwise move a smallest A product to 3–12. Retain the 15 affine
inequalities. The old maximum-deficit pivot has a different rule.

| Branch | Outer | Middle | Extended | Near |
|---|---|---|---|---|
| 0, 8–14 | [.44, .603) | [.603, .609) | [.609, .611) | [.611, .613) |
| 1, 3–12 | [.44, .638) | [.638, .641) | [.641, .643) | [.643, .644) |

* **Outer and middle** still include all 56 representatives. At least
  51 of the 52 contacts of \(C\) are genuine hull edges in the outer
  band. Use [the omission conditions](frame/README.md) on any missing
  spoke, including the opposite chord, four sides and support bounds.
  All 52 are hull edges in the other three bands.
* **Extended and near** have six remaining indices in family 3
  (0, 6, 10, 11, 59, 60), none in family 7 and nine in family 8
  (0, 1, 2, 7, 8, 12, 21, 28, 38). A product on 0–15, 1–14, 2–13 or
  5–12 must be below .559. Of 338 nonempty events, 299 are proved
  impossible. In the near band, a second condition requires a product
  below .550 on that same orbit or below .580 on one of 6–15, 7–12,
  13–16, 14–20.
* **Two crossings** now occur only on 3/77, 8/23, 8/71 and 8/72.
  The first two have 59 contacts. Apply the [polar sum and the
  six intersections](crown59/README.md). The last two have 58 contacts
  and strict signs at both marked pairs. All four have 55 common
  genuine hull edges. They have 6, 54, 21 and 19 subdomains respectively.

The ordinary cases use subdomain 0. For the other cases use the
[exported indices](strict/live.json) together with the whole box.
The 152 subdomains are a cover up to labelling. They are not 152
distinct contact assignments.

## Querying a domain

Run all compilation and tests on Worldstream. From its project directory
use the following environment and examples.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B strict/front.py 0 --band extended
python3 -B strict/front.py 1 --band near --case 8 0 --permutation 2
python3 -B strict/front.py 1 --band outer --case 3 77 --subdomain 2
python3 -B strict/front.py 1 --band outer --case 8 71 --subdomain 0
~~~

Without a case the output uses the previous invariant envelope, a
relaxation. With a case, `null` means this row is already excluded in
that placement and band. Use ordered tuple
`(family, index, subdomain, permutation)`. Product intervals are in
millionths with strict upper endpoints. A row `[i,j,u,v,c]` in
`inequalities` means \(u(10^6t_{ij})-v(10^6t_e)\ge c\) for pivot \(e\).
Each `any_below` list is a disjunction. Any `additional_any_below` list
must also hold. `strictly_larger` orders both displayed pairs with the
larger first. `polar_sum` uses a closed lower and strict upper endpoint.
Keep the [simultaneous signed bounds](venture/README.md), [both
endpoint changes](radii/README.md), [prior diagonal restrictions](necessary/README.md)
and the [earlier entry tests](gate/README.md). Only the original selected
triangulation carries the earlier marked and weak edge hypotheses.

Two options use [the symmetry list](strict/orbits.json). Before the
pivot, `possible_before_pivot` gives 33 low-spoke choices in the
extended and near bands. After the pivot, `placements` gives whole
transported rows for each branch and band, with 96 placements per
branch in each of the two narrow bands. **Use one of these symmetry
choices at a time.** Combining the two independent choices needs a
new coverage proof.

## Stationary search

Use the [31-variable chart](strict/force31.json) directly in event
labels. The first 21 variables are contact products. The next ten
are signed stereographic coordinates on five disks. The rectangular
bounds enclose the disks. The 210 product conditions must still be
applied to the reconstructed vectors.

~~~python
from flint import arb, ctx
from strict import front, inverse

ctx.prec = 256
row = front.query(1, "near", (8, 0, 0, 2))
plan = inverse.chart()
values = [arb(a).union(arb(b))/10**6 for a, b in row["input31_bounds"]]
Y = inverse.recover(plan, values)
excluded = any(v > 0 or v < 0 for v in inverse.residuals(plan, Y))
~~~

An interval residual omitting zero excludes the box. A broad box may
return full unit-coordinate intervals. [The width theorem](strict/FORCES.md#5-a-simultaneous-tolerance-for-the-new-inputs)
applies when all 31 inputs are within .00076 of the exchange values.
The earlier 33-contact chart uses `force33_to_event` and
`force33_intervals` with its own .00070 tolerance and orientation.
Widths do not transfer between different charts.

An important bottleneck is the remaining part of 8/71. Continuing
its lifted energy splits for 900 seconds produced 4,494 new splits
and 1,073 resolved nodes, leaving 3,473 unfinished. This is a search
diagnostic. Neither the sign of a fitted bound nor a stalled search
proves feasibility. See [the search notes](strict/SEARCH.md) for
the continuation data. The 31-variable residuals and the hull
conditions provide additional constraints beyond those used in this
attempt.

## Worldstream replay

The proof code and data are covered by [STRICT.sha256](STRICT.sha256)
and [the entry manifest](venture/checksums.sha256), in addition to
the older manifests. Keep assertions enabled. Rebuild in a separate
project directory with the existing Python environment.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=24 bash strict/replay.sh rebuild"
~~~

| Mode for `strict/replay.sh` | Starting point |
|---|---|
| `extension` | Verified balance result with compiled kernels, both directed tables, generated `continuum/build/strict.cpp` and the flux library. Checks all new reductions, the distance and energy bounds. |
| `reduction` | Same inputs. Stops after the exterior and recovery checks, omitting the optional 8,175 distance and 7,100 signed comparisons. |
| `rebuild` | Verified balance result. Rebuilds the prior tables and libraries as well. |
| `new` | Earlier 390-row result and local inputs. Repeat the subsequent reductions as well. |
| `cached` | Same as `new` using existing verified tables. |
| `previous` | Recheck the local and continuous stages from the earlier 25-family reduction. |
| `all` | Include plantri 5.8 and the earlier stages. |

The full release contains the earlier source and certificates.
The smaller `Thomson21-strict-delta.tar.xz` extracts in the project
root of the balance release. It adds `strict/`, `venture/`,
`crown59/`, the new manifest and these instructions as `STRICT.md`.
The previous README and handoff remain in place on that upgrade.
The [verification log](strict/verified.log) covers the new stages
given the preceding verified result. It excludes numerical discovery
and the earlier census. No complete CAP of global optimality has
been obtained.
