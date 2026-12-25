# Resume the 21-point Thomson proof

**Checkpoint of 16 December 2026.** The full discrete reduction is finished, conditional on the mathematical lemmas and the plantri 5.8 enumeration. **All 25 remaining completion families still require a continuous argument.** There is no global optimality proof yet.

## Paste this into a new session

> Continue Lukas Liehr’s N=21 Thomson problem in this repository. Read HANDOFF.md, ADVANCE.md and advance/final/README.md. Start from the 25 records in advance/compact/open.g6 and the shared chart in advance/final/chart.json. Work toward a rigorous, small computer-assisted proof that runs in under one day on Worldstream. Do all compilation on Worldstream in a fresh directory. No Lean work is needed. First build a checked interval search on the common chart, retaining every compatible completion. Use the existing local entry tests and save replayable witnesses for each exclusion. Report remaining boxes and measured costs separately from proved results.

## First checks

Run from the root of a full checkout. These quick checks do not repeat the energy comparisons.

```bash
python3 -B handoff/check_inputs.py
python3 -B handoff/check_inputs.py --case 8
```

The second command prints the candidate's 39 input intervals in reconstruction order. Each row is `[common_u, common_v, lower, upper]`. Divide the two integer endpoints by 1,000,000 using exact rationals or outward rounding. The [case crosswalk](handoff/cases.tsv) is generated with `--tsv` and checked against the source files.

On the workstation with the configured `worldstream` SSH alias, use a fresh server directory for the committed tree. This also works without GitHub credentials on the server.

```bash
set -euo pipefail
run=$(ssh worldstream 'mktemp -d "$HOME/thomson21-session.XXXXXXXX"')
printf 'Worldstream working directory %s\n' "$run"
git archive --format=tar HEAD | ssh worldstream "tar -xf - -C '$run'"
ssh worldstream "cd '$run' && bash handoff/smoke.sh"
```

Keep `run` for the session. `git archive HEAD` transfers committed files only. Send new experimental files to that scratch directory as needed. The smoke check requires python-flint and uses the existing Worldstream environment. It checks hashes, labels, the energy ceiling, the exported domains and the candidate reconstruction. It does not prove coverage of the continuum.

If a fresh reduction replay is needed, the following commands use that server copy. The first is the current graph reduction. The next two replay the separate local results that can terminate a continuous branch.

```bash
ssh worldstream "cd '$run' && time WORKERS=16 bash advance/replay.sh"
ssh worldstream "cd '$run' && bash replay.sh local"
ssh worldstream "cd '$run' && bash push/check.sh local"
```

The compact release is also installed at `/home/lukas/thomson-n21-20261215/Thomson21-frontier` on Worldstream. It suffices for the reduction. Use the full checkout for the handoff tools, local entry certificates and further research. The verified build used the EPYC 9355P with AVX-512, GCC/G++ 15.3, Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. Keep assertions enabled. [Replay details](advance/README.md) explain the checks and dependencies.

## What remains to prove

For 21 unit vectors let $t_{ij}=x_i\cdot x_j$ and $E=\sum_{i<j}(2-2t_{ij})^{-1/2}$. Normalize every row of the [integer trial](local/reference.txt) to get $P$. It satisfies $E(P)<U=167.6416224$. The [local theorem](local/PROOF.md) isolates a stationary point $X_\ast$ within aligned distance $10^{-99}$ of that table. Its energy begins with **167.64162239927044100739158934228963**.

Every global minimizer admits at least one of the 25 selected triangulations $T$. For every configuration still compatible with a minimum, prove entry to a sufficient local region after an allowed permutation, or give a rigorous exclusion. An energy lower bound strictly greater than $U$ is one sufficient exclusion. The branch containing the candidate needs an equality argument. Reaching the local theorem gives the minimum and uniqueness up to relabelling and orthogonal transformations. The trial table itself is an approximation to $X_\ast$.

The [reduction report](ADVANCE.md) and [scalar log](advance/logs/cert.log) account for 36,356,611 initial triangulations, 36,356,586 excluded and 25 open. The measured stages sum to [1,946.943 wall seconds](advance/logs/times.tsv) with different worker counts. The remaining continuous search has no established time bound. Earlier figures of 36, 9 or 145 open records refer to different lists or more restrictive hypotheses.

## Labels that must stay distinct

All indices are zero-based. The current case is the line number in [open.g6](advance/compact/open.g6), including the candidate at **8**. Cases 0–21 have maximum degree six. Cases 22–24 have one vertex of degree seven. The raw record is 37 bytes including the newline. Preserve the bytes.

| Name | Interpretation |
|---|---|
| `case25` | Row in `advance/compact/open.g6` and `frontier.json` |
| `old145` | Row in the concatenation of `push/force/reduced.g6` and `push/one/bits/open.g6`, also the index for `push/core/cuts.xz` |
| `exact36` | Byte match in `hinges/after.g6`. A dash means no byte match |
| `in_exact9` | Membership in `push/hard/left.g6`. Only the unchanged, crossing-free contact branch was tested there |
| `word` | Eight bits in the order of `chart["quadrilaterals"]`. Preserve leading zeros |
| `projector_tags` | Available affine tests in the old record order |

The candidate is **case25 8 = old145 28 = exact36 14**. A row number is meaningful only within its own list. Use complete records and checked permutations for identity.

For case $j$, let $p$ be `chart["permutations"][j]`. Common vertex $i$ occupies record position $p[i]$. Thus $t^{common}_{ik}=t^{record}_{p[i],p[k]}$. Sort each mapped pair before looking up its slot in the lexicographic list of 210 pairs. `frontier["reference_to_record"]` instead maps the rows of the local reference to **candidate record 8**. The template field `anchor_to_record` has yet another source order.

## First implementation milestone

1. **Start with one common product box.** [chart.json](advance/final/chart.json) gives the union envelope, the 39 inputs in order and ten more shared edges. A tighter start keeps the case-specific boxes from `--case` and a mask of the cases still possible. The 25 words use 49 shared triangulation edges and 22 common oriented triangles. Only two edges are forced contacts across *all* common labels.
2. **Propagate rigorously.** [reconstruct.py](advance/final/reconstruct.py) shows the seven-layer reconstruction on the candidate. It is not a box solver. Intersect every reconstructed product with the relevant bounds in [frontier.json](advance/final/frontier.json). Preserve a branch when wide interval arithmetic makes a denominator or square root inconclusive. The [chart proof](advance/final/README.md) gives the true determinant bound 0.031174872. Retain the candidate as a positive control.
3. **Enforce compatible assignments.** The true contact graph $G$ uses $t\ge .44$. A weak link removes a noncontact edge of $T$ and a marked link adds its opposite pair. Only listed choices are allowed. Write $W$ and $M$ for the numbers of weak and marked links. The selected links share no face, marked opposite pairs must be distinct, and $W+M\le7$, $M\le5$, $W+2M\le10$. Check every possible retained partner before forbidding an omitted contact. See [the pentagon and matching proof](advance/change/README.md). Keep boundary cases covered when splitting.
4. **Try the local tests before splitting.** The [two-copy theorem](push/stationary/README.md) uses Euclidean norm on the 210 unordered Gram entries. It covers radius .4595 about $P$ or .43035 about $Z$. With $E\le U$ and the product cap .792, [the entry proof](push/entry/README.md) covers the simultaneous closed box of half-width .12 around $Z$ as well as two anisotropic boxes. $Z$ is the normalized [exchange table](bridge/saddle.txt), near a distinct [index-one stationary point](bridge/EXCHANGE.md). Transport all 210 labels together. The earlier .13448 bound restricts the possible graphs. Only the smaller .12 box gives the uniform energy conclusion.
5. **Use a replayable stopping rule.** For a box with several active words, an exclusion specific to one word removes only that word. Save the parent box, split coordinate, covering children, active cases and an exact or directed justification for each terminal decision. Start with a small tree including case 8, check that the candidate survives until local entry, and time the hard exterior leaves. Floating-point diagnostics can guide the search. Use a verified bound for each exclusion.

For affine stopping tests, unpack [cuts.xz](push/core/cuts.xz) with Python `lzma` and select the `old145` row. For each cut, transport its **record-order** weights to the common chart through $p$ before evaluating. The sufficient inequality is $18+2^{-42}\sum_{i<k}w_{ik}t_{ik}\le10^{-6}\,\mathrm{limit}$. [The projection lemma](push/projector/README.md) and [transport code](push/core/free.py) give the proof and labelling. A failed sufficient test leaves the box open.

## Provenance and safeguards

- [ADVANCE.md](ADVANCE.md) supersedes the counts in [BASELINE.md](BASELINE.md), [ROUTE.md](ROUTE.md) and [N21-DAY.md](N21-DAY.md). The root `replay.sh` without arguments runs an earlier study.
- The [compact archive](Thomson21-frontier.tar.xz) and `FRONTIER.sha256` are unchanged. The two older source manifests in this checkout track the original README under `BASELINE.md`. The original archives retain their own paths and hashes. [Archive hashes](handoff/archives.sha256) cover all three.
- The local `references/` checkouts are omitted. [SOURCES.md](SOURCES.md) pins their revisions. Some optional discovery scripts depend on scratch files from earlier searches. The released verification uses the saved witnesses.
- No active job is needed to continue. Only the reduction and stated local comparisons have been checked. The project still needs a continuous coverage proof and independent review.
