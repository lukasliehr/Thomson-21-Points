# Closing the 50 remaining assignments with four-point certificates

**24 December 2026.** **All 50 assignments that were open on 17 December are closed.** Together with the earlier reduction this completes the computer-assisted proof that the
known configuration is the unique global minimizer for 21 points. The programs have been replayed from a clean clone. The mathematics still needs review by people, see Section 6.

This file is the summary. [PROOF.md](PROOF.md) contains the complete argument and the file formats, [../PROOF.md](../PROOF.md) the whole chain.

Notation. \(Y=(Y_0,\dots,Y_{20})\) are unit vectors, \(t_{ij}=Y_i\cdot Y_j\), \(E(Y)=\sum_{i<j}(2-2t_{ij})^{-1/2}\), \(U=167.6416224\),
P is the trial solution with \(E(P)<U\), \(X_*\) the certified stationary solution next to it, Z the exchange saddle (`bridge/saddle.txt`).
For a table c: \(d(Y,c)=\min_{O\in O(3)}\|YO-c\|_F\) and \(\delta_c(Y)^2=\sum_{i<j}(t_{ij}-c_i\cdot c_j)^2\). D is the envelope box of the 17 December state.

## 1. Statement and proof

**Inputs from the earlier stages** of this repository, stated precisely in [../PROOF.md](../PROOF.md) as Theorem I1 (Part 4) and step 5.6.
Their complete replay `bend/replay.sh all`, from the graph enumeration on, passed in a fresh copy on 24 December ([log](logs/older_chain_replay.log.xz)) and again from a clean clone on 25 December ([logs](../verification/README.md)).

* (I1) Every global minimizer has a labelling whose products lie in one of 50 boxes. These are the rows listed in `bend/live.json` with the refined intervals of `core/states.py`,
  copied to [certificates/rows.json](certificates/rows.json) by [mkrows.py](mkrows.py) and compared with them by [verify_rows.py](verify_rows.py). All of them lie in D. If two contacts of a row cross, both products are below .5
  (`bend/README.md`, Section 1).
* (I2) A global minimizer with \(d(Y,Z)\le.24499\) or \(\delta_Z(Y)\le.6462\) equals \(X_*\) up to an orthogonal map and relabelling (`gate/annulus.py`, `local/PROOF.md`).

**New here**

* (N1) *Balls.* Around nine further points c (T, W1, W2, V1–V6) the following holds: if \(\delta_c(Y)\le r_c\), then \(E(Y)>U\) or Y lies in the ball of (I2) about a relabelled copy of Z. Section 3.
* (N2) *Cells.* For each cell in Section 2: if Y lies in D and satisfies the conditions of the cell, and \(E(Y)\le U\), then \(\delta_c(Y)<r_c\) for one of the listed relabelled centres c.
  (Cell 1LL lists no centre. There the energy always exceeds U.)
* (N3) *Coverage.* Each of the 50 boxes is covered by the cells and their images under the eight relabellings that preserve D. Exact interval arithmetic, `verify_cover.py`.

**Theorem (conditional on I1 and I2).** Every global minimizer of the Coulomb energy of 21 points on the sphere equals \(X_*\) up to an orthogonal map and relabelling.

*Proof.* Let Y be a global minimizer, so \(E(Y)\le E(P)<U\). Label it as in (I1). By (N3) one of the eight relabellings puts it into the box of a cell. By (N2) it lies in
one of the balls, by (N1) in the ball about a relabelled copy of Z, and (I2) applies. ∎

## 2. The cells

All open assignments share 54 contacts (product at least .44). Only six pairs vary, the diagonals of three quadrilaterals. A **pattern** has three symbols:
the first is N (neither 0–2 nor 1–5 is a contact), 1 (1–5) or 0 (0–2), the second describes 7–16 against 11–17, the third 16–20 against 17–19:
R = first only, S = second only, N = neither, X = both, r = first a contact and second at most .5 (R or X), L = first not a contact (N or S).

| Cell | Conditions beyond the pattern | Symmetry | Cluster orbits | Balls used | Margin |
|---|---|---:|---:|---|---:|
| Nrr |  | 8 | 175 | Z | .00078 |
| 0NN |  | 4 | 228 | T | .00365 |
| 0NX |  | 2 | 434 | T | .00061 |
| NLL |  | 2 | 332 | W2 | .00060 |
| 1LL |  | 2 | 633 | none, E > U | .00076 |
| NrN |  | 2 | 632 | V4 (4 copies), Z | .00046 |
| NrS |  | 2 | 632 | W1 | .00025 |
| 1rr-a | t(1,5) ≤ .48 | 4 | 329 | Z | .00030 |
| 1rr-b | t(1,5) ≥ .48; t(5,12) ≥ .555; t(1,14) ≥ .555 | 4 | 329 | Z | .00045 |
| 1rr-c | .48 ≤ t(1,5) ≤ .53; t(5,12) ≤ .555; t(1,14) ≤ .555 | 4 | 329 | Z | .00037 |
| 1rr-d | t(1,5) ≥ .53; t(5,12) ≤ .555; t(1,14) ≤ .555 | 4 | 329 | Z | .00027 |
| 1rr-e | t(1,5) ≥ .48; t(5,12) ≥ .555; t(1,14) ≤ .555 | 2 | 633 | V3 | .00057 |
| 1rN-a | t(1,5) ≤ .5 | 1 | 630 | V4, V6 | .00034 |
| 1rN-b | t(1,5) ≥ .5 | 1 | 932 | T, V5 | .00026 |
| 1rS-a1 | t(1,5) ≤ .495; t(6,20) ≤ .51 | 1 | 932 | T | .00025 |
| 1rS-a1' | t(5,12) ≤ .495; t(17,19) ≤ .51 — certificate of 1rS-a1, relabelled | 1 | 932 | T | .00025 |
| 1rS-a2 | t(1,5) ≤ .495; t(6,20) ≥ .51 | 1 | 932 | V4 | .00041 |
| 1rS-a2' | t(5,12) ≤ .495; t(17,19) ≥ .51 — certificate of 1rS-a2, relabelled | 1 | 932 | V4 | .00041 |
| 1rS-b | t(1,5) ≥ .495; t(5,12) ≥ .495 | 2 | 686 | T | .00018 |

| Pattern | Assignments covered (case/index of `continuum/open_patterns.json`) |
|---|---|
| Nrr | 3/60, 8/7, 8/28 |
| 0NN | 3/79, 8/12 |
| 0NX | 3/76, 8/10 |
| NLL | 3/56, 3/61, 3/158, 3/166, 7/7, 7/16, 7/37, 8/4, 8/19, 8/38, 8/56, 8/57 |
| 1LL | 3/8, 3/69, 7/0, 7/1, 7/8, 8/8 |
| NrN | 3/59, 3/124, 3/154, 3/159, 3/167, 7/42, 8/21, 8/44, 8/48, 8/49 |
| NrS | 3/6, 3/39, 3/55, 7/24, 8/27 |
| 1rr | 3/10, 8/0, 8/2 |
| 1rN | 3/11, 3/41, 3/68, 7/9, 8/1, 8/9 |
| 1rS | 3/0 |

Certificates of degree 6, 342 MB in total. "Margin" is \(B+\sum_c\lambda_c r_c^2-U\) after rounding, as printed by the exact checker. "Symmetry" is the number of relabellings used
in the certificate. [certificates/cells.json](certificates/cells.json) lists every box, centre, relabelling and multiplier.

**Why this works.** D contains four relabelled copies of the optimum and of Z (see [HISTORY.md](HISTORY.md)), so no certificate can exist on D itself. After fixing the pattern the
region of low energy is a neighbourhood of one copy of Z and a few points of the valley floor next to it. The balls remove this neighbourhood, and four-point moments make
the relaxation tight enough for the rest.

**The certificate.** With multipliers \(\lambda_c\ge0\) the checker proves \(E(Y)-\sum_c\lambda_c\,\delta_c(Y)^2\ge B\) on the box. If \(E(Y)\le U\) and all \(\delta_c(Y)\ge r_c\), then
\(U\ge B+\sum\lambda_c r_c^2>U\), a contradiction. The left side is written as a sum of rooted positive semidefinite forms, squares on triples, and squares on clusters
of four labels with weights 1, \(1-x_e^2\) and the 3×3 Gram minors. [check4.py](check4.py) explains the reduction modulo the vanishing 4×4 Gram determinant. All arithmetic is rational.

## 3. The balls

| Centre | Proved for d up to | r used for δ | Program |
|---|---:|---:|---|
| T, second stationary point | .23499 | .6195 | `tball/annulus_T.py R=.235 alpha=.022` |
| W1 | .22499 | .5931 | `tball/annulus_B.py centre=W1 R=.225` |
| W2 | .21499 | .5674 | `centre=W2 R=.215` |
| V1 | .18999 | .5015 | `centre=V1 R=.19` |
| V2 | .21199 | .5594 | `centre=V2 R=.212` |
| V3 | .22499 | .5936 | `centre=V3 R=.225` |
| V4 | .21999 | .5804 | `centre=V4 R=.22` |
| V5 | .21999 | .5802 | `centre=V5 R=.22` |
| V6 | .22499 | .5937 | `centre=V6 R=.225` |

The method is that of `gate/annulus.py`: the energy change is bounded below by polynomials in the displacement, the three softest directions are covered by a grid, the stiff ones are
eliminated by a matrix inequality. The W and V points are not stationary. They lie on the valley floor between Z and copies of T, and their gradient enters the estimate.

## 4. Replay

    WORKERS=8 bash fourpoint/replay.sh                 # everything below, and the nine balls
    python3 -B fourpoint/verify_cells.py [NAME]        # the cells
    python3 -B fourpoint/independent_check.py [NAME]   # second exact checker, same certificates
    python3 -B fourpoint/verify_cover.py               # coverage of the 50 boxes
    python3 -B fourpoint/verify_rows.py                # the 50 boxes are those of the earlier stage
    python3 -B fourpoint/verify_words.py               # the common envelope and the contact words suffice
    python3 -B fourpoint/tball/base_boxes.py centre=T  # integer proof of the base inequality of a ball

The programs need only this folder and `push/entry/check16.py`, `push/entry/codec.py`, `bridge/saddle.txt`, `push/stationary/second.txt` of this repository, and `verify_rows.py` the files of the earlier stages. On 24 December the
47 checks of that day passed in a fresh directory on Worldstream ([summary](logs/final_summary.log), 11 minutes with 8 workers on a busy server). On 25 December eleven checks were added: the comparison of the rows, the remark on contact words and the nine base inequalities. Lean is not involved, and no program has to be compiled.

## 5. How the certificates were found (not part of the proof)

* `search/fam.py NAME JSON` solves one cell with `split.py` (model), `snt.py`, `fastnt.py`, `kern.cpp`, `csys.cpp` (interior-point solver). `export_split.py` rounds and checks, `packs.py` packs, `addcell.py` adds the cell to the manifest.
* Match only moments that occur in the rooted blocks. In addition the 12–50% least important of these are not matched (key `thin`): `wtable.py` ranks them by their weight in
  finished certificates, `gaps.py` by the disagreement of their copies in a cheap first solution. This made the patterns without symmetry possible
  (27,000 instead of 58,000 coupled unknowns, 15 GB instead of about 45 GB).
* Eliminate clusters by QR and project every search direction on the matching conditions, otherwise runs stall near gap 1e-7.
* [search/specs.json](search/specs.json) has the settings, value, steps and time of every final run, together about 13 hours with 8 to 16 threads on a shared server. `search/data/` has the cluster lists and
  selection tables, `search/base/` the older solver that `fastnt.py` extends, `search/old/` scripts of the first half of the day.
* `landscape/r20.py` samples low-energy configurations and computes the best possible margin of a cell for a given set of balls. This decided where to cut and where a new ball was needed.

## 6. What still needs review

Two reviewers (separate AI agents that were given only the claims and the code) examined the new programs on 24 December 2026. This does not replace a review by people.

* *Cells.* One reviewer re-derived the argument and wrote an independent exact checker in another basis, now [independent_check.py](independent_check.py). It returns the same rational bound
  as `check4.py` for all 17 certificates. The reviewer also evaluated certificates at real configurations, tested 300 random and 27 damaged certificates and 11 wrong cell definitions, and re-implemented the coverage check. No soundness problem was found.
  The weaknesses it named in the wrapper scripts are fixed (silent unknown names, counting in `replay.sh`, coverage from the refined rows). Eight of the 17 certificates were made after the review, with unchanged `check4.py` and `check16.py`.
* *Balls.* The other reviewer re-derived the estimates, compared all coefficients with an independent implementation and searched for counterexamples. No soundness problem was found. The programs now
  check the signs of their constants and the permutation table, and the exploration mode was removed. All nine balls were proved again afterwards.
  Since 25 December `base_boxes.py` proves the one inequality that these programs test in double precision a second time with integers.

Still open to review by people:

* the inputs (I1) and (I2), in particular the graph enumeration and the geometric lemmas of the 15–17 December notes. Their programs were re-run, see Section 4, but the mathematics was not reviewed again,
* `check4.py` with `push/entry/check16.py`, and `tball/annulus_T.py`, `annulus_B.py` with their `algebra_*.py`.
