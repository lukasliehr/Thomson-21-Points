# A single certificate reduces four exterior tests to two

This small addition assumes the verified [63-row checkpoint](../joint/README.md), including the [exchange-table test](../push/stationary/README.md). Extract the addition in that project root. With the Worldstream Python environment and assertions enabled, run

~~~bash
sha256sum --quiet -c SHORT.sha256
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B core/entry.py --short
~~~

There are no new subdivisions or compiled kernels. The [witness](short8.xz) is 1,209,036 bytes. See [the replay](short-check.log). The checker uses the original exact labelled three-point comparison and expands the orbit data before testing all pairs and triples. The extra permutations in `alternatives.json` are only used by another route.

On the [old envelope](../joint/events.json) put \(t_{ij}=x_i\cdot x_j\). Make the following two sets of additional assumptions.

| Floor | All pairs on which to impose it |
|---|---|
| .629 | 8–14, 8–15, 10–12, 10–15, 11–12, 11–13, 13–19, 14–19 |
| .658 | 3–12, 3–13, 4–12, 4–15, 9–13, 9–14, 14–18, 15–18 |

Then the rational calculation in [entry.py](entry.py) proves
\[
 E-.008\sum_{i<j}(t_{ij}-c_{ij})^2>167.640167347942787504
\]
where each \(c_{ij}\) is within \(10^{-9}\) of the corresponding Gram entry of the normalized exchange table \(Z\). Since a minimizer has \(E<167.6416224\), the off-diagonal Gram norm about \(Z\) is below .427. This is within the old .43035 criterion. A minimizing tuple under these two sets of assumptions is congruent to the isolated stationary solution up to permutation.

For a counterexample choose \(e\) minimizing \(t_f-M_f\) on the 16 pairs, where \(M_f\) is the corresponding floor. By the eight checked permutations one may relabel the **entire** configuration so that either \(e=(8,14)\) and \(t_e<.629\), or \(e=(3,12)\) and \(t_e<.658\). In either case
\[
       t_f-t_e\ge M_f-M_e
       \quad\text{for all 16 pairs } f.
\]
Use the invariant envelope or transport every exact row and all its data by the same permutation. If minima tie, either choice is valid. These are necessary exterior tests. They have not been excluded, so global optimality remains open.
