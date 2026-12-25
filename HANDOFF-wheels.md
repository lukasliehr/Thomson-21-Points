# Resume the 21-point proof

**16 December 2026.** Read [the current result](core/README.md) and [the geometric lemmas](core/GEOMETRY.md). Global optimality remains open. The certified interval is \(167.6300139608<E_{\min}<167.641622399270442\). The [previous handoff](HANDOFF-63.md) describes the exact contact assignments and original selected triangulations used as input.

## The remaining task

Eliminate every global minimum outside the congruence class of \(X_*\). There are **two exterior events** up to verified permutations. Use the [machine-readable cover](core/exterior.json). Each event contains 15 simultaneous relative inequalities, the trigger interval and the extra disjunction for its near band. All integer endpoints are in millionths with strict upper bounds.

| Branch | Representative \(e\) | Full interval | Near band |
|---|---|---|---|
| 0 | 8–14 | [.44, .619) | [.611, .619) |
| 1 | 3–12 | [.44, .648) | [.643, .648) |

On the 16 spokes the floors \(M\) are .619 and .648 respectively, with corresponding weights \(w=.008,.005\). Pick a maximum of \((M_f-t_f)/w_f\). Keep \(w_e t_f-w_f t_e\ge w_e M_f-w_f M_e\). In [the output](core/exterior.py) each `inequalities` row `[i,j,a,b,c]` means \(a(10^6 t_{ij})-b(10^6 t_e)\ge c\). If the selected product lies in the near band, at least one of the eight rows `[i,j,v]` in `near_any_below` must have \(10^6 t_{ij}<v\). In either band retain the individual and aggregate [exterior exclusions](gate/README.md) and the [main-label count constraints](necessary/README.md).

The envelopes contain every transported assignment. Proving a contradiction throughout each of the two larger domains suffices. For a finer search start with one exact row from the 63-row list and retain all eight permutations unless an independent symmetry argument eliminates some. All 504 projections remain nonempty in each event. This cover reduces the choice of a worst edge, with the discrete disjunction still present inside the domain.

Add the [signed restrictions from the six sectors](core/WINDING.md) to either branch. These are simultaneous consequences beyond the exported interval envelope. They give a disjunction over eleven specific edges or a sum of univariate positive parts.

The following commands run inside the project on Worldstream.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B core/exterior.py 0
python3 -B core/exterior.py 1 --band far
python3 -B core/exterior.py 0 --case 8 0 --permutation 2 --band near
python3 -B core/controls.py
~~~

## Geometry to exploit

Start with [the 35-variable system](core/FORCES.md). Read the 35 pairs in [force35.json](core/force35.json) from the current 210 intervals, keeping the exterior labelling. Both pivots are among them. Points 5 and 17 are uniquely recovered by a contraction using force balance at 0 and 6. Only these 35 inputs need subdivision. The code example in the proof gives a direct interval test of the 35 remaining torque equations. The stronger option in `enclose` uses the .521 and .537 outer bounds. When a box is wide, retain the original product and energy comparisons. A failure to reject a box with the torque equations alone gives no evidence that a solution exists.

Use the graph \(C\) of 52 edges from [the new cover](core/exterior.json). The 28 edges away from vertices 12–15 are guaranteed convex hull edges. They delimit four six-sided disks each with one of those centers, four triangles and five quadrilaterals. A spoke missing from a projected hull triangulation must have product below .4712 and must be replaced by its unique opposite chord, of product above .3811. At most two nonconsecutive spokes can be missing at any one center.

Every quadrilateral angle is below \(\pi-.01\). The reference triangulation in [corners.json](core/corners.json) works for angle equations and a purely geometric reconstruction. The separate 39-input plan in [exterior.json](core/exterior.json) works without imposing stationarity. It attaches vertex 17 using its contacts with 6 and 7 after reconstructing the product on 6–7. Both plans work across both branches. Keep the original triangulation from the exact-row output for the old supporting and mark-specific restrictions. The original signed certificates and the older width tests have their own labels and products.

A promising next calculation is an energy comparison on a band of the extremal deficit. The linear inequalities admit 15 nonnegative prices. Use the 52 fixed contacts and the two extra angle identities at each split quadrilateral. In the near band explicitly price the additional failed floor among the other eight spokes. A separate hull route can use the four independent hexagonal disks with their allowed spoke replacements. Any proof needs a complete covering argument, including in case 8, index 0.

## Quantitative and local controls

[energy.json](core/energy.json) uses original indices, with the weakest leaf of its original signed tree recorded before the additional substitutions. The overall weakest is case 8, index 27, path `1100111`. Use [states.py](core/states.py) to restore the older signed positions and intersect them with current bounds. Read [delta.xz](core/delta.xz) for replacement subtrees. A negative signed comparison does not exclude a cell. [The earlier restart script](coupled/search/resume.py) remains useful for proposing comparisons at the old positions. [Search notes](core/SEARCH.md) describe the new models.

The [local tests](gate/bounds.json) apply to aligned distance .24499, Gram distance .6462, projector score .04720 and the sum of squared deviations on \(C\) up to .01440 under their respective hypotheses. Use [screen.py](gate/screen.py) on the ordered 210 intervals. The second stationary table is a negative control. Keep the optional switch score tied to its own choice of labels.

## Worldstream replay

The goal is a small rigorous computer-assisted proof verifiable within one day on Worldstream. Compile only on Worldstream, in a fresh project-specific directory, with assertions enabled. No Lean translation is required.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=14 bash core/replay.sh new"
~~~

| Mode for `core/replay.sh` | Starting point |
|---|---|
| `short` | The verified 63-row theorem and earlier exchange-table result. One certificate gives two events at .629 and .658. No new compiled kernel is needed. |
| `extension` | The 63-row checkpoint including its compiled scalar kernels, adaptive library and both tables. Run all new stages. |
| `after-gate` | Same inputs, plus an already verified `bash gate/replay.sh`. |
| `new` | Earlier 390-row checkpoint and local inputs. Rebuild both resolutions of the directed tables and the subsequent reductions. |
| `cached` | Same as `new` using existing verified tables. |
| `previous` | Recheck the local and continuous stages from the earlier 25-family reduction. |
| `all` | Include the earlier plantri 5.8 census and all subsequent stages. |

The [short route](core/SHORT.md) and 35-variable checks also ship separately in `Thomson21-two-tests.tar.xz`. Extract it in the project root of the previously verified 63-row archive. No compiled tables are needed for these additional checks.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c SHORT.sha256
sha256sum --quiet -c FORCES.sha256
python3 -B core/entry.py --short
python3 -B core/forces.py
python3 -B core/turns.py
python3 -B core/winding.py
~~~

The [small addition](core/tiny-test.log) took about 7 seconds. The [full extension](core/checked.log) ran in 4 minutes 10 seconds in a fresh copy using the existing 63-row result. The subsequent [repeat after the local tests](core/final35.log) includes the additional winding check. These measurements exclude the prior enumeration and proposal searches.
