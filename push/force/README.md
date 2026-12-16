# Forcing a shared edge by two face bounds

The [two records](../tail/batch.g6) surviving the six full shards after the [diagonal tests](../tail/README.md) can both be eliminated. The [certificate](proof.xz) is 49,500 bytes. It consists of 18 integer vectors, each with a full graph6 record, using exactly the 1,220-coefficient layout of the diagonal proof. [check.py](check.py) reads only those vectors and their [group lengths](steps.json). No optimization enters verification.

## Lower bounds conditional on a bit

The [checker](verify.cpp) differs from [the previous one](../tail/verify.cpp) only in retaining seven numbers at each face and exporting them as well as the original total. For a face with its sides in opposite-corner order, index the numbers by a three-bit mask. A set bit means the corresponding edge is weak. Use bits of weights 1, 2 and 4. All three sides cannot be weak since an inserted link component uses at most three faces in a path. Thus the legal local masks lie in 0 through 6. The code checks that the mask 7 has no active node and that interpolation on each segment respects its mask, including at the duplicate copies of .44.

Write \(V\) for the returned lower bound on the scaled trial difference and \(C_f(m)\) for these face tables. The integer
\[
 A=V-\sum_f\min_m C_f(m)
\]
retains all the other terms. Let \(M_f\) be the masks consistent with the currently forced edges. A genuine counterexample must satisfy
\[
 A+\sum_f C_f(m_f)\le0,\qquad m_f\in M_f
\]
with the same bit on both incident faces of each edge. All inequalities in this paragraph apply separately for every certificate vector. Different vectors can have different positive energy scales.

## Exact redistribution of costs

For an unfixed edge \(e\) separating faces \(f,g\), write \(F_a,G_a\) for the two minima in the respective faces subject to bit \(a\). For any integer \(d\), add \(d\) to the weak entries of the first face and subtract it from the weak entries of the second. This leaves every compatible total unchanged. The choice
\[
 d=\left\lfloor (G_1-G_0-F_1+F_0)/2\right\rfloor
\]
balances the differences up to one unit. Skip an update if either bit has become impossible. Five sweeps suffice for these witnesses. There is no convergence requirement.

After the sweeps let \(B=A+\sum_f\min_{M_f} C_f\). A positive \(B\) or an empty mask set is a contradiction. Otherwise a conditional lower bound for bit \(a\) is
\[
 B + \big(F_a-\min_{M_f}C_f\big)+\big(G_a-\min_{M_g}C_g\big).
\]
If this is positive, the opposite bit is compulsory. An absent conditional entry means that bit is already impossible. Repeating the test with the new restrictions is valid by induction. All arithmetic after the directed face bounds uses Python integers. [price.py](price.py) applies different witnesses in turn. Only their logically forced edge decisions are shared.

## The two proofs

The second record is excluded by a single factor vector after redistribution. On the first record two vectors force 18 strong edges. Three independent tests of the weak alternative force three more. Under those 21 restrictions, another ten weak alternatives are excluded individually. A single final comparison starting from these 31 strong edges is contradictory. Each conditional assumption is removed before continuing, except for decisions whose opposites have already been excluded. The [scalar replay](audit.log) checks the graph bytes, edge ordering and every implication, including ties at the cutoff. The weaker side of the cutoff was enlarged to include the endpoint, which preserves each required bound.

Run `bash push/force/replay.sh` in the package. This includes the preceding 487-certificate replay. The supplementary test on degree-six families uses the same implication rule. No complete-shard result asserts that the other 994 residues have similar difficulty.

## Degree-six supplement

The [supplement](supplement.xz) contains two vectors for each of thirteen degree-six completions. A one-byte count and a single 37-byte adjacency record precede the two vectors for each accepted case. The same checker starts with no bit fixed, and iterates the two comparisons. This leaves [57 degree-six families](reduced.g6). Their positions relative to the old exact-contact records are [checked separately](../core/final.log). The numerical proposal scripts are optional.
