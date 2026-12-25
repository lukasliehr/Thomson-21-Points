# From the three completions to contact assignments

The [continuous graph comparisons](PROOF.md) leave cases 3, 7 and 8. This note explains the further implications for the actual contact graph and how to reproduce the remaining domains. Indices \(t\) in the witnesses below are zero-based positions in the lexicographic list of unordered pairs in **the individual graph6 record**. A set of changes \(S\) specifies the symmetric difference between \(E(T)\) and \(E(G)\).

## Excluding simultaneous changes

A changed edge of \(T\) is weak, with product below .44. A changed nonedge of \(T\) is a promoted contact, with product at least .44. The first step tests assumptions of the form \(A\subseteq S\). It leaves all unmentioned decisions free.

[conflicts.py](conflicts.py) converts the final [common intervals](remaining.json) into the individual record orders. Each comparison in [incompatible.xz](incompatible.xz) fixes only the sides of .44 specified by \(A\), propagates the geometric implications and proves a strictly positive lower bound using [the integer kernel](PROOF.md#3-the-lower-bound-evaluated-at-a-node). It then transports \(A\) by verified graph automorphisms preserving the interval array. A contradiction holds for every superset, with every contact assignment not yet specified. The order in which the numerical search considered hypotheses is immaterial.

| Case | Surviving link choices before conflicts, weak / marked | Labelled assignments before | Comparisons | Forbidden subsets after permutation | Labelled assignments after |
|---|---:|---:|---:|---:|---:|
| 3 | 16 / 8 | 205,316 | 392 | 779 | 1,258 |
| 7 | 8 / 3 | 856 | 42 | 79 | 288 |
| 8 | 11 / 7 | 22,474 | 130 | 466 | 903 |
| Total | 35 / 18 | 228,646 | 564 | 1,324 | 2,449 |

The [expanded forbidden sets](forbidden.json) are checked against the archive. They do not purport to list all impossible subsets.

## Checking the finite enumeration

[patterns.py](patterns.py) lists the available weak and marked links under the masks of the [no-pentagon reduction](../advance/change/README.md) and current intervals. Every remaining undecided nonedge has just one listed marked partner, checked directly in [contacts.py](contacts.py). At a marked link we require the possibility of the diagonal order, the retained cap and four contact sides. The following necessary tests give the two counts in the table when run without and with the forbidden subsets.

* Enumerate sets by increasing link position. Disallow reuse of either incident face or an added pair. Erasing every chosen link from \(T\) gives the underlying map \(R\), whose degree must stay at least three. Inserting a mark into \(G\) leaves its retained diagonal in \(G\) and adds the opposite pair.
* Write \(W\) for the number of weak links, \(M\) for the number of marks. Enforce \(W+M\le7,\ W+2M\le10,\ M\le5\). Prune a set containing a proved forbidden subset. All these restrictions on the selected links persist under further additions.
* At every possible stopping point check the degrees of \(G\), between four and seven, with at most eight vertices of degree four or seven. Require exactly two common contacts for the ends of each promoted diagonal. Its crossed quadrilateral supplies two. Another would give a third contact triangle on that diagonal, impossible by [the crossing argument](../structure/PROOF.md) and the [common-contact proof](../push/structure/PROOF.md). The degree and common-contact tests decide whether to count the current set. A failing set can still have valid descendants, which the code continues to visit.

This enumeration is a relaxation. For example, it does not assert there is a simultaneous geodesic realization of any retained set.

The [independent enumeration](audit.py) starts from every subset of at most seven undecided products. It reconstructs the incident triangles from the endpoints and recomputes both graphs directly. Comparing the complete sets of changed pair indices checks the recursion, including the empty assignment and every endpoint convention. The two enumerations agree in all three families.

## Checking an exact contact hypothesis

Take any one enumerated \(S\). Set \(G=T\mathbin{\triangle} S\) and impose all 210 sides of the contact threshold, including equality on contacts. Now all common **contact** neighborhoods are known. With no common contact the [proved gap](../push/structure/PROOF.md) excludes \([.02,.60]\). Use upper endpoint .02 for a noncontact and lower endpoint .60 for a contact. For noncontacts with common contacts, repeat the subset Cauchy–Schwarz calculation of [Section 2](PROOF.md#2-propagation-within-each-product-box) with these neighborhoods. Propagate again.

The trees in [contacts.xz](contacts.xz) use the same format as [the previous binary covers](PROOF.md#4-covering-and-symmetry). Each root fixes **exactly** \(S\). A proof on one such domain removes its verified images. It need not remove a superset. The checker verifies the graph bytes, the initial interval digest and every terminal lower bound, then regenerates all images and the uncovered list. The [open file](open_patterns.json) stores one representative per surviving orbit. Orbit reduction relabels a whole tuple, so no geometric symmetry of the minimizing configuration is assumed.

## Consequences of the exact comparisons

The [replay](contacts.log) makes the following partition. A proof count refers to one complete tree in the assignment's orbit representative. Each comparison is one terminal check. The labelled counts include all images.

| Completion | Input representatives | Trees proved | Comparisons | Labelled left | Representatives left |
|---|---:|---:|---:|---:|---:|
| 3 | 638 | 424 | 1,818 | 422 | 214 |
| 7 | 157 | 74 | 250 | 151 | 83 |
| 8 | 252 | 159 | 558 | 314 | 93 |
| Total | 1,047 | 657 | 2,626 | 887 | 390 |

[profile.py](profile.py) checks all surviving images and the [degree table](profile.log). In every case \(W+2M\le5\). This improves the old ceiling 10 by a factor of two. As \(M\) counts crossed quadrilaterals, \(M\le2\). The counts of edges are \(57-W-M\) in \(R\) and \(57-W+M\) in \(G\). Both graphs have degrees four through six and at most three degree-four vertices. The only possible case of five changes has \(M=0\) and \(W=5\). The two remaining representatives are case 3, indices 212 and 213.

To check 4-connectivity, reconstruct \(R\) by deleting from \(T\) the weak links and retained marked links. Every three-vertex deletion is checked by a traversal of the induced graph on the other 18 vertices. A smaller separating set could be enlarged to three vertices while leaving one vertex in each of two components, so this test suffices. Relabelling preserves the result, and \(G\) contains \(R\).

[The map file](maps.json) groups the representatives by the full pair of edge lists \((R,G)\). Starting with any directed edge and either orientation, traverse the remaining cyclic neighbor lists of \(R\) in breadth order. At each vertex start the list with the incoming neighbor. Give the vertices successive labels as discovered. Retain the lexicographically least pair of full edge lists, breaking ties by the permutation. Equality of codes comes with an explicitly checked isomorphism. The 110 first lists and 171 pairs of lists give upper bounds without needing a converse about uniqueness of embeddings. A member `[j,i,p]` uses case \(j\), representative \(i\), with map vertex \(v\) at record position \(p[v]\). These numbers are separate from the reference indices of the three-case chart.

The grouped lists can share an inequality whose hypotheses concern only \(R,G\). A face of \(T\), its choice of diagonal, and its pair intervals can depend on the member. For such a bound take the union of the member domains or prove it for every member individually.

## Looking up a subproblem

Run the following after replay, or read the stored verified outputs.

~~~bash
python3 -B continuum/contacts.py --show 8 0
~~~

For each case representative 0 has \(S=\varnothing\). The example selects the candidate completion with the unchanged contact graph. The output gives the weak and promoted pairs, a 39-coordinate box with vertex labels, and all 210 intervals, **in reference order**. Integer endpoints are in millionths with a strict upper endpoint. The box screener accepts closed intervals, so passing the same endpoints there slightly enlarges the box. To recover the pair in the individual record, use `remaining.json` and send each reference index \(i\) to `permutations[str(j)][i]`. This order differs from the earlier nine-case alignment.

The [family log](replay.log) and the generated case list distinguish exclusions from live domains. A record surviving the checks provides no evidence of a second minimizer.
