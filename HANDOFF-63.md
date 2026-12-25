# Resume the 21-point proof

**16 December 2026.** Read [the current result](joint/README.md) first. Global optimality is open. The certified interval is \(167.6280225723<E_{\min}<167.641622399270442\). There are **63 representatives** in the [live ID list](joint/live.json), 27 in case 3, 12 in case 7 and 24 in case 8. Representatives retain the original zero-based indices of [the 390 input assignments](continuum/open_patterns.json). Case 8, index 0 contains \(X_*\).

## The main remaining problem

Show that every global minimizer is congruent to \(X_*\) up to a permutation and orthogonal transformation. The [four-event reduction](joint/README.md#from-63-representatives-to-four-exterior-tests) gives an explicit target. Every counterexample can be relabelled into one of four branches. In each branch a specified edge \(e\) has product \(t_e<L_e\), and every one of the 24 spokes \(f\) satisfies \(t_f-t_e\ge L_f-L_e\). The representatives are \(0,15\) at .587, \(8,14\) at .631, \(6,15\) at .641 and \(3,12\) at .662. The 52 edges of \(C\) are guaranteed contacts throughout.

The event intervals in [events.json](joint/events.json) are a relaxation of the union over exact assignments and relabellings. Use the full simultaneous inequalities when possible. A promising comparison would price the relative lower bounds with nonnegative multipliers, retain the shared triangle angles and use the exact quadrilateral alternatives. Another route is to construct a labelled three-point bound on each enlarged event domain. A proof on an entire enlarged domain covers its subcases. A proof on an individual exact assignment only covers the branches in its own verified tree.

## Keep the labels consistent

* **54-edge chart.** [chart.json](joint/chart.json) uses the same fixed 32 triangles for all 63 entries of `domains`. The 39 inputs in `reconstruction` are all uncrossed contacts. Its tree starts at \(1,14,18\). Each three-bit `word` selects one diagonal of each quadrilateral in `choices`. The corresponding two contact indicators in `contacts` give the actual status of both diagonals. The field `to_record` maps chart positions to record positions. All 210 product slots follow lexicographic unordered-pair order. Endpoints are integers in millionths with strict upper bounds.
* **52-edge exterior labels.** [events.py](joint/events.py) uses eight permutations of \(C\) to choose a representative of the most violated floor. These permutations can move the two additional fixed contacts of the 54-edge chart. For an exact case, transport the triangulation, contact statuses and all intervals together. With an individual 63-row representative, retain all eight permutations unless an independent reduction is proved. In particular testing only the identity permutation on every case does not cover the four branches.
* **Signed energy trees.** [energy.json](joint/energy.json) stores `[index,strict_lower,path,number_of_leaves]` under each original family number. The trees in [signed.xz](coupled/signed.xz) include the intermediate set of 88 original representatives, of which 25 have since been excluded. Each tree starts in its original record with the exact change set from `continuum/open_patterns.json`. A path uses 0 for the low branch and 1 for the high branch. The high branch can impose simultaneous restrictions on an orbit preserving the whole current box. Use [the restart program](coupled/search/resume.py) to restore these branches. The weakest live endpoint occurs at 8/2, path `1001110`. For 8/0 the weakest path is `00011110`. A signed lower bound below \(U=167.6416224\) cannot prove exclusion.

In the 54-edge labels, the [spoke inequalities](stability/README.md) can be used as written, with [verified domain inclusion](joint/extension.log). The older 39-product radius tests and the [intermediate charts](HANDOFF-88.md) use other product lists. Do not copy their radii to this new reconstruction.

## Worldstream

Keep the target of an independently checkable proof taking less than one day of verification on Worldstream. Compilation belongs on Worldstream in a project-specific directory. Assertions must stay enabled. No Lean conversion is required.

~~~bash
set -euo pipefail
run=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson21-work.XXXXXXXX"')
rsync -a --exclude .git --exclude 'delivery/' --exclude '*/build/' ./ "worldstream:$run/"
ssh -o BatchMode=yes worldstream "cd '$run' && WORKERS=14 bash joint/replay.sh new"
~~~

The incremental command starts at the three-family result and its local prerequisites. The [first clean replay](coupled/fresh.log) rebuilt the directed tables and took about 6 min 32 s. The [final extension](joint/extension.log) used the same tables and took about 1 min 23 s. These separate runs used 14 workers on the shared machine. Their time is independent of the earlier census and is not an estimate of the missing proof.

| Mode | Dependencies |
|---|---|
| `new` | Accept the 390-representative input and prior local results. Rebuild the directed tables. |
| `cached` | Same inputs, reuse hash-checked tables after an earlier run. |
| `extension` | Accept the verified 88-representative checkpoint in this directory, including its loaded proof dependencies and compiled kernels. |
| `previous` | Recheck the local and continuous stages from the earlier 25-family reduction. |
| `all` | Include the earlier plantri 5.8 census and all subsequent stages. See [the census notes](advance/README.md). |

Run these commands within the Worldstream copy. The first example gives the envelope of branch 0. The second keeps assignment 8/0 after a specified permutation. The third returns the original record order, for use with the old interval checker.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B joint/events.py 0
python3 -B joint/events.py 1 --case 8 0 --permutation 2
python3 -B continuum/contacts.py --show 8 0
~~~

[The search instructions](coupled/SEARCH.md) give the optional builds for repricing the weakest signed leaf and testing the angular lift. Separate scratch experiments from the archived proofs. The original signed verifier, the new interval comparison and the exact matrix tests must accept a covering collection of witnesses before an improvement counts.
