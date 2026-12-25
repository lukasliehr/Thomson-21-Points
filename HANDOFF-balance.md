# Resume the 21-point proof

**16 December 2026.** Read [the current results](flux/README.md), [three-point recovery](flux/RECOVERY.md) and the [verified log](flux/verified.log). Global optimality remains open. The current interval is \(167.6300139608<E_{\min}<167.641622399270442\). The previous [wheels handoff](HANDOFF-wheels.md) covers the earlier 63-row result, old angular and spectral comparisons, and their indexing.

## Open target

Prove that a global minimum in the exterior of the established uniqueness regions is impossible. The [live list](flux/live.json) contains 58 representatives, or 129 labelled assignments, in cases 3, 7 and 8. The indices are those in [the original list of 390](continuum/open_patterns.json). The five new complete exclusions are 3/40, 3/123, 7/17, 7/57 and 8/22. All original intervals and the individual [later bounds](core/states.py) are still required. Case 8/0 includes the candidate and must be treated by entry or an equivalent equality argument.

Six assignments allow two crossings. Cases 3/77 and 8/23 have the only remaining graph with 59 contacts. The other four are 3/155, 8/70, 8/71 and 8/72. In 8/70 both selected crossing diagonals have strictly larger products than their partners. Eliminating the six assignments would prove a single-crossing bound. The other 52 assignments would still be open.

## Continuous domains

In the two eight-element orbits \(B,A\) of 8–14 and 3–12 put \(M_B=.619,M_A=.648\), \(w_B=.008,w_A=.005\). Choose \(e\) maximizing \(\theta=(M_e-t_e)/w_e>0\). Relabel the whole configuration to put \(e\) at its representative. Keep all 15 other inequalities \(w_e t_f-w_f t_e\ge w_e M_f-w_f M_e\). Ties are allowed.

| Branch | Near | Middle | Outer |
|---|---|---|---|
| 0, \(e=8\)–\(14\) | [.611, .619) | [.603, .611) | [.44, .603) |
| 1, \(e=3\)–\(12\) | [.643, .648) | [.638, .643) | [.44, .638) |

Both near and middle have all 52 genuine hull edges. Enforce all the corresponding nonpositive signed support residuals from [the hull proof](frame/README.md). In the outer band at most one spoke can be absent, its product must be below .4498, and the sum of positive support residuals is below .0245. Use [the omission list](frame/atlas.json) for each row in the main labels. Only the original selected triangulation has all the earlier completion hypotheses.

Apply both [near-band conditions](radii/thin.json), the [two-endpoint changes](radii/ends.json), the [signed tests](radii/screen.py), the [earlier entry tests](gate/screen.py) and the [diagonal counts](necessary/README.md). The optional switch score requires compatible labels of its own.

From the project directory on Worldstream the following commands show a coarse envelope or an individual assignment.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B flux/front.py 0 --band near
python3 -B flux/front.py 1 --case 8 0 --permutation 2 --band middle
python3 -B flux/front.py 1 --case 8 70 --band outer
~~~

There are 464 transported rows per branch, 396 different selected triangulation and contact graph pairs, and 123 different strings on the ten diagonals. The envelope is a relaxation. Each row uses lexicographic unordered pairs and integer millionths, with a strict upper endpoint. A row `[i,j,a,b,c]` in `inequalities` means \(a(10^6 t_{ij})-b(10^6 t_e)\ge c\). For `strictly_larger` the first product of each pair exceeds the second. `if_near` is conditional on \(\theta\le1\). The `near_any_below` tests in the earlier handoff have been strengthened.

## Thirty-three input products

For an exact row `force_to_event[i]` gives the event label of point \(i\) of the [33-product chart](flux/force33.json). This permutation generally differs from the one defining the branch. `force_intervals` already applies that change of labels. When splitting in the 33 variables, transport all the original restrictions too.

~~~python
from flint import arb, ctx
from flux import front, inverse
ctx.prec = 224
row = front.query(0, "near", (8, 0, 2))
plan = inverse.chart()
vals = [arb(a).union(arb(b))/10**6 for a,b in row["force_intervals"]]
X = inverse.recover(plan, vals)
excluded = any(y > 0 or y < 0 for y in inverse.residuals(plan, X))
~~~

In recovery labels the anchor pairs 0–4, 9–2 and 20–17 have weighted sum above 1.65 with weights \(1,1,3/4\). The six cross products satisfy the strict bounds in [the proof](flux/RECOVERY.md#1-choosing-the-three-points). The algorithm gives enclosures only for admissible completions. Broad boxes can yield full coordinate intervals for the missing points. A zero-containing residual is inconclusive. The [controls](flux/controls.py) include a box around the trial and a deliberately perturbed one. The new uniform width .00070 is about the exchange table in recovery labels. The previous [35-variable](core/FORCES.md) and [39-variable](core/README.md) constructions use different lists.

## Worldstream replay

The goal is a small rigorous computer-assisted proof verifiable within one day on Worldstream. Compile only on Worldstream in a project-specific scratch directory. Keep assertions enabled. Use the existing Python environment. No Lean translation is required.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=11 bash flux/replay.sh rebuild"
~~~

| Mode for `flux/replay.sh` | Starting point |
|---|---|
| `extension` | The verified wheels result with its compiled kernels, both directed tables and the generated `continuum/build/strict.cpp`. Rebuild the two new integer variants and verify all new stages. |
| `recovery` | Same inputs. Verify the four weighted comparisons, the force reduction and the 33-product width theorem alone. |
| `rebuild` | Verified wheels result, with both resolutions of the directed tables and all required kernels rebuilt in the scratch copy. |
| `new` | Earlier 390-row result and local inputs. Repeat the subsequent reductions as well. |
| `cached` | Same as `new` using existing verified tables. |
| `previous` | Recheck the local and continuous stages from the earlier 25-family reduction. |
| `all` | Include plantri 5.8 and the earlier stages. |

The smaller transfer package `Thomson21-balance-delta.tar.xz` extracts in the project root of the previous wheels archive. It adds `frame/`, `radii/`, `flux/`, `FLUX.sha256` and a copy of these instructions under `BALANCE.md`. The [discovery notes](flux/SEARCH.md) include a restart procedure. The [log](flux/verified.log) measures the additional stages, excluding the previous census and numerical searches.
