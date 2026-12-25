# Resume the 21-point proof

**16 December 2026.** Start with [CONTINUOUS.md](CONTINUOUS.md). The [25-family handoff](HANDOFF-25.md) describes the input to the current work. The original enumeration and local theorems remain prerequisites. The current proof leaves **3 completion families, 887 labelled assignments and 390 representatives**. A full global proof is still missing. The certified lower endpoint is **167.6201313368**. The [energy table](continuum/energy.json) is indexed by the same case and representative numbers as [the live assignments](continuum/open_patterns.json).

## Work on Worldstream

Keep the target of a small computer-assisted proof with under one day of verification on Worldstream. Compilation belongs on Worldstream in a fresh directory, with assertions enabled. No Lean work is needed. The following transfers the current filesystem contents, including new files that may not be in a Git commit.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude '.work.*' --exclude 'delivery/' --exclude 'continuum/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && bash handoff/smoke.sh"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=8 bash continuum/replay.sh"
~~~

The last command checks the incremental reduction from 25 and some local controls. For the entire new package including energy bounds and all local dependencies use `bash check21.sh new` in the same project root. See [the complete dependency order](CONTINUOUS.md#replay) for the previous census and separate local theorems. Reusing the table files in the same directory is possible with `bash continuum/replay.sh cached`. Search code lives in [continuum/search](continuum/search/README.md). It is outside the proof. Only integers and directed enclosures justify a terminal result.

## Start from a verified domain

Run the following inside the Worldstream copy with the project environment active.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B continuum/contacts.py --show 8 0
python3 -B continuum/contacts.py --show 3 212
python3 -B continuum/contacts.py --show 3 213
python3 -B continuum/screen.py
python3 -B continuum/regions.py --case 8 0
~~~

There are 214 representatives in case 3, 83 in case 7 and 93 in case 8. Indices start at zero. The first representative of each is \(G=T\). In case 8 that includes the candidate. The last two representatives of case 3 are the only remaining five-change patterns and have no crossing. These are useful test cases for a stronger inequality.

* [open_patterns.json](continuum/open_patterns.json) stores changes in the **record's** lexicographic list of 210 pairs. A changed triangulation edge is removed and a changed nonedge is added. Call `contacts.subproblem(case, index)` to apply the assignment, all interval consequences, and the final relabelling. The result includes an ordered 39-row `coordinate_box` as `[i,j,lo,hi]` and all 210 intervals.
* [remaining.json](continuum/remaining.json) uses the **reference** order of [reference.txt](local/reference.txt) directly. Case \(j\) sends reference index \(i\) to record index `permutations[str(j)][i]`. The three words are `10`, `11` and `00` for cases 3, 7 and 8. The common edge set consists of `coordinates` and `remaining_common`. The primary 39 products are ordered for reconstruction along a tree of faces. `breadth` gives a separate four-layer order.
* [maps.json](continuum/maps.json) gives an alternative grouping into 171 pairs of adjacency lists. Each member is `[case, representative, order]`. Here `order[i]` is the original record position of map vertex \(i\). Use one member's triangulation-specific inequalities only on that member, unless the hypotheses have been verified across the group.
* The earlier [open.json](continuum/open.json) is the nine-family intermediate result. [chart.json](continuum/chart.json) uses the candidate **record** as its common order. The earlier charts and the 39 inputs in the previous handoff use different permutations.

Domain endpoints are integers in millionths with a strict upper endpoint. The box screener accepts **closed** endpoints in the primary input order. For an exact-assignment box one can pass `[[lo,hi] for i,j,lo,hi in box["coordinate_box"]]` and `mask=1 << case` to `screen.screen`. This relaxes the exact-assignment constraints to the family during screening. A surviving mask means the test is inconclusive. To retain every assignment-specific interval use [regions.py](continuum/regions.py) with `--case FAMILY INDEX` and optionally `--box FILE`. This also applies the affine Z and edge stopping tests in reference order.

## Remaining mathematical target

Prove, for each live assignment, that a global minimizer reaches one of the local uniqueness regions, or that its energy exceeds \(U=167.6416224\), or that it violates a necessary condition. All terminal tests must use one consistent labelling. The [velocity test](continuum/CURVE.md) only needs simultaneous bounds on the primary 39 inputs. The [extended comparison](extend21/README.md) gives other sufficient tests, including the affine Z threshold 36290 in millionths and the Gram radius .5542. The [second table](push/stationary/second.txt) gives an exclusion region independent of the contact assignment.

The nominal candidate has a triangulated contact graph with no crossing. Thus case 8, representative 0, requires a local equality argument. Splitting the entire 39-dimensional rectangle uniformly would create many empty or inconclusive cells. The successful outer searches instead refitted an inequality on selected product intervals, including nonedges. The [case 5 search](continuum/search/last.py) gained leverage from bounding the surrounding sides before narrowing several short diagonals.

For a new attempt, focus on a certificate that **forces local entry** on the unchanged case 8 and isolates the nearby exchange in cases 3 and 7. The weakest bounds in the three families are on case 3 index 0, case 7 index 24 and case 8 index 1. Their existing signed trees are in `continuum/lower.xz`. Each top-level key is the case as a string. The corresponding list contains `[changes, tree]` in the order of the representatives. A negative comparison is useful as a starting point for refinement but cannot close a branch. A useful negative control is the second table. For each of the 390 representative domains keep a coverage tree, verify the live intervals at every node, and record a reproducible reason for each discarded child. The entire starting envelope still passes the quick box screen. No time bound for a complete proof follows from the present replays.
