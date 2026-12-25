# How the four-point route was found (working notes, 24 December 2026)

The current statement is in [README.md](README.md). These notes were written in the morning, before the contact patterns were closed.
Sections 5 and 6 are outdated.

**24 December 2026. Global optimality remains open.** This folder continues from the 17 December state on Worldstream
(`~/thomson21-bend-check.VVGg6nCz/Thomson21-bend`), which is newer than this repository's `HANDOFF.md`.
Only the statements in Section 1 are proved, and they rest on two earlier theorems: a minimizer has a labelling in the
envelope D, and the certified ball about Z. Section 5 is the current plan. Sections 2–4 record how it was found. Everything else is floating-point exploration.

Notation as in the earlier notes: \(t_{ij}=Y_i\cdot Y_j\), \(U=167.6416224\), \(E^*\) the energy of the trial solution P,
Z the exchange saddle, T the second stationary point, \(\delta_X=\|g(Y)-g(X)\|\) on the 210 products. D is the box
`flux/live.json['envelope']`, copied to [certificates/envelope.json](certificates/envelope.json). B, A, D1, D2 are the spoke
orbits of 8–14, 3–12, 0–15, 6–15. A spoke is called *broken* when its product is near the floor .44.

## 1. What is proved

All statements are for labelled tuples Y in D with \(E(Y)\le U\). Conclusion "known" means that Y is the trial solution, by the
certified ball \(\delta_Z\le.6462\) of `gate/annulus.py`.

| Statement | Replay | Time |
|---|---|---:|
| **Ring cell.** If \(t_{0,2},t_{1,5}\le.45\), the four ring products \(t_{6,7},t_{6,20},t_{7,16},t_{16,20}\ge.44\) and \(t_{8,17},t_{10,17},t_{11,17},t_{17,19}\le.47\), then Y is known. Margin .00147. | `verify_cells.py ring44` | 18 s |
| **Spoke cell.** If D1 ≥ .55, B ≥ .59 and A ≥ .63 on all their products, then Y is known (before: .559, .609, .641). | `verify_cells.py cell55` | 18 s |
| **Ball about T.** If \(d(Y,T)\le.23499\) or \(\delta_T\le.6195\), then Y is known (before: .14999 and .3962). It has energy above U or lies in the certified ball about one of two relabelled copies of Z. | `tball/annulus_T.py` | 6 min |
| **One diagonal is small.** \(\min(t_{0,2},t_{1,5})<.45\). | `verify_diagonals.py` | 14 s |

The ring cell removes representative 8/7 completely and the part \(t_{1,5}\le.45\) of 8/0, which contains the optimum itself.
The cells use degree 8 and 35 orbits of four-point clusters. [certificates/cells.json](certificates/cells.json) lists boxes,
permutations and files. [certificates/replay.log](certificates/replay.log) has the outputs.

    python3 -B fourpoint/verify_cells.py            # both cells
    python3 -B fourpoint/verify_diagonals.py
    python3 -B fourpoint/selftest_check4.py         # floating cross-check of the four-point checker
    python3 -B fourpoint/tball/annulus_T.py R=.235 alpha=.022     # python-flint needed, one thread

**An exact checker for four-point certificates.** [check4.py](check4.py) extends `push/entry/check16.py`. A cluster of four
labels contributes a sum of squares in its six products with weights 1, \(1-x_e^2\) and the 3×3 Gram minors. Modulo the
vanishing 4×4 Gram determinant it splits into polynomials on the four triples, which are subtracted from the triple
identities, and a four-point remainder that is charged in absolute value. All arithmetic is rational. The statement and its
reason are in the file header. On a test certificate (degree 6, box D, 8 cluster orbits) it returned \(E^*-.041294823\), and
the floating value was \(E^*-.041294466\). [selftest_check4.py](selftest_check4.py) evaluates the cluster squares directly at real
configurations and agrees with the extracted triple polynomials to 1e-7. The checker has not been reviewed independently, and I
did not replay the earlier theorems (box D, ball about Z) in this session.

## 2. Why the exterior looked so hard

**D contains relabelled copies of the optimum.** The exchange

    0 4 15 8 1 18 13 19 3 10 9 20 14 6 12 2 17 16 5 7 11

is an involution. It swaps the contacts 0–15, 11–13, 13–19 with the pairs 0–2, 6–20, 6–7 and fixes the other 49 pairs of C
as a set. With its images under the eight symmetries it gives four copies of Z at distance .515 from Z, reached through the
four copies of T. Four copies of the optimum itself, at distance .488 from Z, lie **strictly inside D** (every interval holds
with slack at least .00057). No method can therefore prove \(E>U\) on D minus the balls about Z, P and T. The copies have to
be removed by relabelling or covered by their own balls.

**A box-type reduction.** Fix \(\tau\) and take a labelling in D. If \(t_{0,2}\ge\tau>t_{0,15}\) and
\(t_{6,7},t_{6,20}\ge.44\), the exchange produces a labelling whose 52 fixed pairs are again at least .44 and whose first
diagonal is below \(\tau\). (This uses that the bounds of D hold for *every* labelling with all 52 pairs at least .44. Please
check this quantifier against the earlier notes before relying on it.) By symmetry it remains to treat

| Cell | Conditions | Symmetry | Least \(E-E^*\) found |
|---|---|---:|---|
| A(τ) | both diagonals ≤ τ | 8 | contains Z; P only if τ ≥ .441 |
| B(τ) | \(t_{0,2},t_{0,15},t_{2,13}\ge\tau\), \(t_{1,5}\le\tau\) | 4 | .00015 at τ=.50 (valley between P and T) |
| C(τ) | both diagonals ≥ τ | 8 | .034 at .46, .015 at .44. **Excluded for τ ≥ .45** |
| L(τ) | \(t_{0,2}\ge\tau>t_{0,15}\), one of \(t_{6,7},t_{6,20}\) < .44 | 1 | .0079 at .45, empty for τ ≤ .44 |

In A(.50) one broken spoke costs at least .0042 (B), .0053 (D2), .0074 (D1). In A(.45) the costs are .0079, .0090, .0150.

## 3. What the three-point relaxation misses

The labelled three-point bound stalls on D and more degree does not help. Its pseudo-solution is a mixture with about four
broken spokes. Its moments on triangles agree with real triangles, its moments on rhombi are far from those of any four real
points. Adding moment blocks for four-point clusters repairs this. Values are (bound − E*), with λ=.0002 about Z:

| Domain | Three-point, degree 8 | 35 clusters, degree 8, h=3 | 35 clusters, degree 8, h=4 |
|---|---:|---:|---:|
| D | −.0340 (degree 10: −.0288) | −.0168 | −.0108 |
| A(.50) | | −.0102 | −.0047 |
| A(.42) | | −.0034 | −.0003 |
| K1: D1≥.50, B≥.55, A≥.60 | −.0082 | −.0015 | |

At degree 6 on D: −.0642 without clusters, −.0416 with the 8 rhombi, −.0276 with 35 clusters (a vertex and three of its
neighbours), −.0205 with 175. Here h is the half degree of the cluster blocks. All h=4 entries and the cluster entries for A
and K1 come from the fast solver. They are primal values whose duals did not converge well, so they show where the bound lies
and are not bounds themselves. The degree-10 value uses capped features.

Things that do **not** help: 28 five-point clusters of half degree 2 (−.02123 against −.02126), rooted features restricted to
low degree on far pairs, angle sums alone (−.0340 to −.0306).

## 4. Local side

Outside {soft distance ≤ .4, stiff distance ≤ .2} about Z the energy exceeds E* by at least .008 in the relabelling-reduced
box, but outside the present balls only by .0013. A larger local theorem is therefore worth much more than small gains in the
global bound. At five points of the valley and stiff energy .005 a matrix norm bounds the cubic part of the energy by 22–36% of
the quadratic part ([landscape/tube3.py](landscape/tube3.py)). With simple norm estimates of the fourth-order terms the
complete bound still **fails at that energy**, so the lifting used in `gate/annulus.py` or a sharper treatment of the
fourth-order terms is needed.

*Later on 24 December:* the lifting did work at T, see Section 1. For A(.42) and A(.45) the existing ball \(\delta_Z\le.6462\) would suffice. The landscape allows a penalty
\(\lambda(\delta_Z^2-.6462^2)\) with λ up to about .008 and .005. For B the ball about T (radius .3962) is too small.

## 5. The remaining cases are contact patterns (this supersedes the cells of Section 2)

In the joint chart every open representative has the 52 pairs of C and 6–7, 6–20 as contacts, 8–17 and 10–17 are never contacts,
and only six pairs vary. Write a pattern as three symbols: first quadrilateral N (no diagonal), 1 (1–5) or 0 (0–2), then the
quadrilaterals of 7–16 and 16–20 with R (ring contact only), S (17-spoke only), N (neither), X (both). The 50 representatives
have only 28 contact patterns. Local searches ([landscape/r1.py](landscape/r1.py), [r2.py](landscape/r2.py)) indicate

* the minimum over **every** pattern lies within distance .26 of Z, so the relabelled copies of Section 2 are gone,
* outside the balls about Z and T the energy exceeded \(E^*\) by at least .0013 already with the old T ball.

**Fixing the pattern is what makes the SDP tight.** Degree 6 on A(.42) gives −.0134. With all four ring contacts it gives −.0012,
and −.0007 outside the Z ball. Degree 8 closes that cell (+.0015). Pattern 1RR (contains the optimum) at degree 6, without
ball constraints: −.0014.

Best possible margin of one certificate \(E-U\ge\sum\lambda_c(\delta_c^2-r_c^2)\) per pattern, from sampling
([landscape/r8.py](landscape/r8.py)):

| Pattern | 0NN | NRX | NNN | 1NN | NSS | 1SS | NNS | NRN | NRS | 1RN | 1RS | 1RR |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| T ball .3962 (old) | .0023 | .0045 | .0021 | .0034 | .0017 | .0032 | .0016 | .0028 | .0013 | .0005 | .0005 | .0002 |
| T ball .6195 (now) | **.0091** | .0045 | **.0040** | .0034 | **.0033** | .0033 | **.0029** | .0028 | .0013 | .0012 | .0011 | .0002 |

In the last four columns two copies of T sit on both sides, and one averaged certificate cannot use both balls. With both balls as
hard constraints the least energies are .0021 (NRS), .0023 (1RR), .0032 (1RN) and .0024 (1RS, also using a relabelled copy of Z).
Cutting such a cell between the two copies recovers this.

## 6. Next steps

1. Run the pattern cells with [search/fam.py](search/fam.py). Groups have order 8 (NRR, done), 4 (1RR), 2 (NRN, NRS, NRX, NNN, NSS,
   0NN, 1NN, 1SS) or 1 (the mixed ones, best merged with their mirror image). Degree 6 with a group of order 2 has 120–124 cluster
   orbits, a dense core of roughly 30,000 unknowns and about 8 GB. **These runs have not been started. They need an agreed number of
   cores on Worldstream.** I expect 0NN, NNN, NRX, 1NN and 1SS to be the easiest.
2. Where degree 6 is not enough: degree 8 for 1RR (group of order 4), a cut between the two T copies, or splitting spokes with the
   state option of [search/split.py](search/split.py).
3. `export_split.py NAME fam` turns a finished run into an exact certificate, then add it to `certificates/cells.json`.
   `verify_cells.py` accepts any number of balls about relabelled copies of Z and T.
4. Independent review of `check4.py` and `tball/`.

## 7. Running things

The scratch directory is `~/thomson21-finish.uF4MuBsW` on Worldstream, environment in `lean/env.sh`.

* `sdp/entry/search/quad.py NAME JSON` accurate solver, for certificates (h ≤ 3 in practice). `export4q.py NAME` rounds the
  solution and runs `check4.py`. Use `"noorient":1`, the checker accepts no orientation constraints.
* `sdp/entry/search/fam.py NAME JSON` and `run_split.py` (with `split.py`, `snt.py`, `fastnt.py`, `kern.cpp`, `csys.cpp`): the
  current solver. Native assembly, any relabelling group, optional states for single pairs, constraints `outZ`, `outT`, `broken`.
  Dual residuals reach 1e-9, so its results can be exported. The degree-8 ring cell took 10 minutes with 14 threads and 2 GB.
* `qnt/qnt5.py NAME JSON` older solver with a nodal basis, for exploration up to h=4. Its dual residual stays near 1e-3 or
  larger, so it does not produce certificates yet.
* `landscape/` holds the searches behind the energy margins. They are local searches from many starts, not proofs.

~~~bash
cd ~/thomson21-finish.uF4MuBsW/sdp/entry/search
SCRIPT=quad.py bash lc.sh NAME 12 '{"D":8,"L":12,"lam":0.0002,"center":"Z","group":"8","h":3,"noorient":1,"quads":["rhombi","allstars"],"box":{"0,2":[-1,0.42]}}'
bash ex.sh NAME
~~~

A degree-8 run with 35 clusters takes about 4 minutes on 12 free threads for h=3 and about 10–15 minutes for h=4.

## 8. What the solver taught us (evening of 24 December)

* 95 cluster orbits at degree 6 are as good as 35 at degree 8. Going from 95 to 175 orbits gains about .0004.
* Match only moments that occur in the rooted blocks: a product of powers of the three products of a triangle occurs there exactly if largest plus smallest exponent is at most 3.
  About 18% of the conditions used before never touched a rooted block.
* Of the remaining conditions the least important 30–50% can be left out. The exact checker needs no change, because the certificate simply has coefficient zero there. Ranking by weight times
  disagreement of the copies (`gaps.py`) loses .0003 at 30%, ranking by weight alone .0007. In the final unsymmetric runs the predicted loss was below .0002.
* Interior-point steps became much longer with a damped second-order term and up to three limited further correctors per factorisation (`fastnt.py`): steps .1 became .5 to .9.
* Eliminate clusters by QR and project every search direction on the matching conditions, otherwise runs stall near gap 1e-7.
* A cell closes when its sampled room is about .0025 or more. The relaxation itself loses .001 to .0024. `pseudo.py` shows which product an undecided run mixes. Pattern 1rS was decided by a cut at t(6,20) = .51 found this way.
* Dead ends: degree 4, capped rooted features for distant pairs, five-point clusters of low degree, polynomial penalties for spoke floors, one averaged certificate for two copies of T, symmetrising a pattern
  with its mirror image when only one side has the contact.
