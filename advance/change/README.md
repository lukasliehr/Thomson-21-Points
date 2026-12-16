# Structural deductions on the last 25 completions

All indices refer to [the final graph6 file](../compact/open.g6). Edges use increasing lexicographic order of the two vertex labels. The threshold is .44. Each tested statement is conditional on a global minimizer with the particular completed triangulation of the [cover theorem](../../cover/COMPLETION.md). This is sufficient since every minimizer admits such a completion.

## Forced edges and forbidden crossings

A weak edge is an inserted noncontact diagonal. A marked choice at an edge of the completion means that this edge is the retained contact diagonal in a crossed quadrilateral. Its opposite pair is an omitted contact. Proving a marked choice impossible does not necessarily forbid the opposite pair when more than one edge has that opposite.

For each of the 25 graphs, [orbits.py](orbits.py) constructs edge permutations by backtracking on degrees, neighbor degrees and adjacency to all already mapped vertices. A completed permutation is a bijection on 21 vertices and must send the 57 edges bijectively to the 57 edges. Any such relabelling transports a valid energy implication. We need only the isomorphisms explicitly checked. There is no assumption of symmetry of the minimizing points.

The 1,425 edge positions reduce to 919 orbits. [verify.py](verify.py) first imposes the weak alternative for one representative and applies the [conditional integer argument](../../push/force/README.md). On contradiction all images of that edge are forced strong. A second round uses only the first round's forced decisions. For a tested mark on \(uv\) with opposite vertices \(x,y\), all five edges of the two faces are strong and \(xy\) is a contact. The [patch](patch.py) restricts that one nonedge to the marked part of its radial table. All these conditions are necessary by the crossing completion theorem. The mark tests use the first round's restrictions only.

| Stage | Stored successful vectors | Cumulative forced strong | Cumulative forbidden marked choices |
|---|---:|---:|---:|
| [Initial](early.xz) | 501 | 754 | 0 |
| [Conditional](late.xz) | 130 | 951 | 0 |
| [Marked](marked1.xz) | 586 | 951 | 878 |

Each record in the three compressed files is two bytes, the family and the edge index, followed by 1,334 signed little-endian 32-bit integers. For a weak test the second byte is the edge index plus one, reserving zero for an unrestricted comparison. For a marked test the edge index is unshifted. No energy comparison in these files uses a precomputed floating score. The [replay](replay.log) regenerates [the allowed choices](allowed.json). Membership in those lists says only that the choice still needs consideration.

## Eliminating the pentagon

**Theorem.** In the .44 contact map of a minimizer, after erasing crossing diagonals, every face has three or four sides.

The only other possible face is a pentagon. Any triangulation of it has two weak diagonals sharing a vertex and belonging to the same middle triangle. Conversely, two weak sides of a triangular face must be part of the unique pentagon by the completion theorem. The cluster comprises exactly three triangular faces, and its five rim sides are all strong. Enumerate pairs of still possible weak sides of a face, modulo the already checked automorphisms, and require those five rim contacts. The fan root loses two edges when returning to the map \(R\). If any vertex has remaining degree three after removing these two edges, no more incident edges can be removed since \(R\) is 3-connected.

This leaves 158 cases, with endpoints included. [holes.py](holes.py) checks [126 immediate contradictions](penta.xz) and [28 refinements](retry.xz). The first format has three index bytes, family and two edges, and one integer vector. The refinement files include a one-byte vector count after those indices. Every comparison starts with the forced strong edges and the two weak assumptions. We additionally allow implications within the branch. A proof does not transfer temporary deductions to another assumption.

[Four cases](holes.json) remain after these steps. For them use [constrain.py](constrain.py). An omitted diagonal can be a contact only if some permitted marked edge has it as its opposite pair. A mark cannot use a diagonal or a rim side of this pentagonal hole. A diagonal is weak, and each rim side already touches a triangle belonging to the hole. Also a vertex already at degree three in \(R\) cannot lose a retained marked edge. Thus, for any nonedge with no remaining possible marked partner, [the final patch](bonusgen.py) can omit the marked part of the radial minimum. The new comparison is weaker than imposing all possible implications on the other nonedges, so overinclusion is safe.

[seal.py](seal.py) verifies the last [six integer vectors](four.xz) on all four cases, after recomputing the allowed pairs. A contradiction follows either from the face test or if the forced number of weak edges exceeds seven. The [first replay](holes.log) and [last replay](seal.log) leave no possible pentagon. These deductions occur *after* verifying all cases of the initial cover. None of the preceding comparisons assumes the new theorem.

## Finite assignment count

All weak and retained marked choices therefore use disjoint pairs of faces. They form a matching in the 38-vertex dual. A weak link means deleting the corresponding edge of \(T\) in the actual contact graph, while a mark adds its opposite pair. Distinct marked links cannot add the same pair. In \(R\), both colors remove the shared edge.

[matching.cpp](matching.cpp) visits links in increasing order and deletes from further consideration each link sharing a face. It enforces \(W+M\le7, W+2M\le10, M\le5\), no duplicate omitted pair and minimum degree three in \(R\). It counts a node once, so every partial matching counts as a possible final choice. The last level can simply count the two sets of eligible next edges. [degreecount.cpp](degreecount.cpp) also enforces that the resulting contact graph has degrees four through seven with at most eight vertices of degree four or seven. Its four-bit degree fields cannot underflow since the remaining map has degree at least three, and cannot carry since at most five promoted pairs can raise a degree.

These are deliberately relaxed counts. Before the new per-edge exclusions the matching model counts 84,811,673,991 choices. Using the masks it counts 2,137,407,841. Adding the true-degree restrictions reduces this to 1,516,285,857. These totals count labelled choices, including the empty matching. They are upper bounds for the discrete search and have no realizability assertion. See [the matching count](count.log) and [degree accounting](degreecount.log). The energy proof uses tables and simultaneous bounds. It does not need to visit all these assignments.
