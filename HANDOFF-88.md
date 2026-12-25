# Resume the 21-point proof

**16 December 2026.** Read [COUPLED.md](COUPLED.md) first. Global optimality remains open. The certified interval is \(167.6280225723<E_{\min}<167.641622399270442\). The [390-representative handoff](HANDOFF-390.md) describes the previous checkpoint. Use the same case and representative IDs throughout, without compact renumbering.

## Replay on Worldstream

Keep the target of an independently checkable proof taking less than a day to verify on Worldstream. Compilation belongs on Worldstream. Use a new directory, with assertions enabled. No Lean conversion is required.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=14 bash coupled/replay.sh new"
~~~

The incremental command uses the three-family reduction and local theorems as inputs. Use `previous` to replay from the 25-case reduction, `all` for the older census too, or `cached` to reuse tables from a previous run. The [clean log](coupled/fresh.log) includes the stability certificates, combined exclusion and lower-bound trees, incidences, common subgraph proof, chart tests and finite obstruction. See [the full chain](COUPLED.md#proof-methods-and-replay).

## Choose the labels before doing arithmetic

All pair slots run through the lexicographic unordered pairs of 0 through 20. Upper bounds are strict and integer units are millionths. Three different representations are useful.

* **One plane graph.** [skeleton.json](coupled/skeleton.json) gives the common 51 edges, quadrilateral choices, 26 oriented faces and 39 reconstruction products. Each element of `domains` has the original `case` and `index`, a map `to_record` from these labels into the original record, a six-bit `word` for the selected diagonals, two contact bits per quadrilateral and all 210 intervals. The first 51 contacts plus the ten `extra` slots suffice to describe every possible \(G\). Read [the proof](coupled/SKELETON.md) for the exact ordering. This chart has a single face tree on actual contacts, with every base edge given.
* **Three family labels.** [labels.json](coupled/labels.json) and [domains.json](coupled/domains.json) keep the two-bit descriptions 10, 11, 00 for cases 3, 7, 8. The 49 shared contacts and 11 variable slots describe a choice from each verified automorphism orbit. [residual.py](coupled/residual.py) generates the intervals, including the new crossing caps, and can impose the extremal-edge inequalities. The 39-product tree in these labels differs from the one above and the older tree in `continuum/remaining.json`.
* **Original record.** The [signed archive](coupled/signed.xz) and all exclusion trees start with the actual `changes` entry at the original index of [open_patterns.json](continuum/open_patterns.json). A change toggles membership in \(T\). These lists and slot IDs can differ from the selected 49-edge representative. Use the original `contacts.exact` and `branches.children` to restore a path. [resume.py](coupled/search/resume.py) implements this directly. It also checks the stored signed lower bound at the requested leaf.

In a Worldstream copy with the project environment active, these commands exercise the first two charts and retrieve the original pattern for comparison.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B coupled/skeleton.py
python3 -B coupled/residual.py 8 0
python3 -B coupled/residual.py 8 0 --edge 0 15
python3 -B continuum/contacts.py --show 8 0
~~~

Both the [one-sided and uniform 24-product tests](stability/README.md) have been checked for the first two charts. The earlier [.0039, .0045 and .0034 tests](continuum/CURVE.md) use the old list of 39 products and its own labelling. A sufficient condition on a specific list of edges does not automatically transfer to another list.

## Live cases and a next argument

[The 88 live IDs](coupled/live.json) split into 41, 20 and 27. The [signed results](coupled/energy.json) store the original index, strict lower endpoint, path to the weakest leaf and leaf count. Case 8, index 2 has the lowest endpoint, on path `1001110`. The next tied region in numerical scale includes case 8, index 0, path `00011110`. An energy comparison strictly above \(U\) cannot work on the entire latter representative because it contains the candidate. Start with [the restart commands](coupled/SEARCH.md) to reprice a leaf without the old discovery directories.

A possible new route is to work on the 51-edge graph, retain the six quadrilaterals explicitly and couple the corresponding face costs more strongly. The 26 common triangles, all with actual contact sides, allow one reconstruction and shared angular constraints. In the 3-quadrilateral class only map codes 145, 146 and 147 survive, all with identical \(R\). They give a small test for a new comparison. If two crossings are present, [the joint power bound](prune/RIM.md) forces one of them to have retained product below .60076 and omitted product below .51825 simultaneously. That disjunction has not been used in the signed energy trees.

For a separate entry route use [the exterior cover](stability/branches.json) in the three-family labels. The 39 extremal branches are representative choices for a **whole family**. On a fixed assignment either transport all the data by the same permutation or start with all entries in its `combined` list. On a branch at \(e\), impose \(t_e<L_e\) and \(t_f-t_e\ge L_f-L_e\) on every listed \(f\). The helper implements the interval consequences. Passing one branch settles only that branch. Keep a covering argument, a checked reason for each discarded interval and the signed bound on each unresolved one. The second stationary table is a useful negative control.

The remaining goal is either a strict exclusion or local entry on every possible minimizer. None of the search estimates, physical centers or surviving graphs alone proves that endpoint.
