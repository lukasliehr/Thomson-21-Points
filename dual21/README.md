# Four completion families excluded by binary product bounds

**Cases 4, 12, 20 and 21 are excluded.** The conclusion uses the post-cut intervals in [continuum/open.json](../continuum/open.json) in the order of the [25 graph6 records](../advance/compact/open.g6). The [continuum replay](../continuum/verify.py) must first establish these intervals. The bounds in this folder allow all changes of the contact assignments still permitted by those hypotheses.

The [Worldstream replay](replay.log) verified 979 terminal inequalities, each strictly excluding the energy ceiling 167.6416224. Of these, 958 use the standard 96-node face table and 21 use the finer 156-node table. No branch uses a local stationary-point entry test, and no branch terminates on an empty interval. The four witness files total 2,893,768 bytes. With four workers and both tables already built, the full command took 47.51 wall seconds. This timing excludes the prefix proof and numerical discovery.

| Case and witness | Initial representatives | Further splits on longest path | Comparisons | Fine comparisons | Smallest integer numerator |
|---|---:|---:|---:|---:|---:|
| [4](case4.xz) | 36 | 15 | 126 | 5 | 89,935,296,107 |
| [12](case12.xz) | 64 | 17 | 284 | 12 | 63,294,630,158 |
| [20](case20.xz) | 16 | 20 | 85 | 0 | 2,995,067,536 |
| [21](case21.xz) | 64 | 13 | 484 | 4 | 710,916,066 |

## Covering argument

Use the record labels without applying the common chart permutations. Number the 210 unordered vertex pairs in lexicographic order starting at zero. Select the following six pair indices in each record.

| Record | Indices |
|---|---|
| 4 | 74, 105, 137, 160, 182, 198 |
| 12 | 3, 5, 82, 149, 171, 189 |
| 20 | 2, 5, 62, 105, 127, 150 |
| 21 | 20, 46, 82, 125, 194, 196 |

Let a subset of the six indices specify exactly which products are below .5. The other selected products are at least .5. Each of the 64 subsets is a separate possibility. Products in the lower part may lie on either side of the .44 contact threshold. The six tests were chosen because the cost of the separate face minima was sensitive to their product ranges.

An automorphism of the triangulation transports the two attached triangles and the opposite pair at each edge together. The underlying energy, contact and crossing statements, and supporting inequalities are invariant under this relabelling. [tree.py](tree.py) only uses permutations verified on all edges by [Domain](../continuum/domain.py) that preserve the entire root box and the selected index set. For each representative it explicitly inserts all image subsets into the covered set and checks equality with the 64 subsets. This does not assume any symmetry of the actual vectors.

At a representative intersect all six intervals and apply the necessary implications in `Domain.refine`. At an internal node labelled by index \(t\) and integer \(v\), split the corresponding product at \(v/10^6\). The lower child retains products strictly below the cut and the upper child retains products at or above the cut. In particular any equality follows the upper child. Call `Domain.child` separately on each side, without transferring these further restrictions to other edges. Both children are checked.

Every terminal node requires an empty interval proof from those implications or a strictly positive integer lower bound from [the energy kernel](../continuum/kernel.py) with the actual domain and that leaf's supplied coefficients. Each bound uses the branch's original graph.

## Multipliers at a shared product

Write \(a\) for a shared diagonal product. Let \(b,c\) be the other products of a face at this edge and put \(R=b+c-1-a\), \(D=1+2abc-a^2-b^2-c^2\). The [diagonal inequalities](../push/tail/README.md) bound the sum of \(R/\sqrt D\) on both incident faces by zero on a weak edge. On a strong edge with a unique opposite-pair incidence the sum of \(R\) is at most zero. These statements can be multiplied by any nonnegative function of \(a\), because its argument is identical on both faces. This allows different prices near the threshold and near the shortest possible diagonal.

The [shared checker](../continuum/ranges.hpp) uses a nonnegative constant plus a nonnegative multiple of \((.44-a)/.141\) on the weak interval. On the strong interval it uses a nonnegative multiple of \(\max(0,(.59-a)/.15)^2\). The strong price vanishes when the incidence condition fails. The signed [nodal redistributions](../continuum/balance.hpp) contribute opposite prices to the two incident faces and cancel at every product by linear interpolation. The remaining interpolation, geometry and coefficient-rounding estimates are inherited unchanged from the [continuum checker](../continuum/patch.py).

## Replay

From the repository root in the Worldstream scratch directory used for the continuum run, with its Python environment active, run

```bash
# Run only if the fine checker and tables have not already been built.
bash continuum/fine.sh tables
WORKERS=4 python3 -B dual21/verify.py
```

Append one or more record numbers to the verification command to select a subset. The checker may also be called as `verify(j, boxes)` with a dictionary of interval arrays after `kernel.init()`. Each compressed JSON file stores the exact graph6 record without its final newline, the case index, the SHA-256 digest of the 210 pairs of signed little-endian 32-bit endpoints, and one tree per representative. A comma-separated string of low indices names the tree, with a single dash for the empty set. A split is `[pair, endpoint, lower, upper]`. A leaf is `[price_cap, coefficients]` with 1,391 integer coefficients, or `[price_cap, coefficients, 156]` for the fine table. An empty list requires an interval contradiction. No floating score or solver termination flag is an input to verification.

The [proposal search](campaign.py), [refinements](finish.py), [alternative subtrees](targeted.py) and [packing](pack.py) are optional discovery code. The runs used a scratch copy of the continuum fit library, numerical seeds and intermediate arrays. The search first split near .50 or .53 on further potential diagonals. In case 12, three .47 cuts on pairs 208, 155 and 45 closed the final difficult region in five comparisons. The replay needs only the supplied compressed witnesses and the verified continuum inputs.
