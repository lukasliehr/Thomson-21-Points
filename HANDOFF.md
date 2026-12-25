# Handoff

**25 December 2026.** The computer-assisted proof for 21 points is complete. [PROOF.md](PROOF.md) lists all steps. The replay from a clean clone passed ([verification/](verification/README.md)). Open are an independent review and a Lean verification.

## Where to start

* To understand or review the proof: [PROOF.md](PROOF.md), then the notes linked there.
* To run it: [VERIFY.md](VERIFY.md), `bash check.sh`.
* To formalize it: [LEAN.md](LEAN.md). It lists the stored data, what checkers compute from them, the leaves that use machine numbers, shortcuts and everything that is not needed.

## Review first

1. The written arguments without a program: the plane map $R$ (`structure/PROOF.md` §§4, 6), the completion (`cover/COMPLETION.md`), the two inequalities at an edge (`push/tail/README.md`).
2. The family inequality in [advance/stored/README.md](advance/stored/README.md) and its integer program `advance/middle/verify.cpp`.
3. The new part: [fourpoint/PROOF.md](fourpoint/PROOF.md) with `check4.py`, `push/entry/check16.py`, `tball/annulus_T.py`, `annulus_B.py`. Two AI reviewers found no error in it. No person has reviewed it.
4. The kernels with double precision intervals in Parts 3 and 4 (`coupled/interval.hpp`).

## Rules of the project

* Compile and run on Worldstream, in a directory of its own: `ssh worldstream`. Leave other folders there alone, and ask before starting jobs with many cores or much memory.
* Keep numerical proposals apart from checked statements.
* Files covered by a checksum list (`*.sha256`, `SHA256SUMS`) are inputs of replays. Do not change them without a new replay.

## State on Worldstream

`~/thomson21-finish.uF4MuBsW` holds the solver runs of the last step and the clean clones of the final replay. `~/thomson21-bend-check.VVGg6nCz/Thomson21-bend` is the 17 December state, now contained in this repository byte by byte, except for the front page, the handoff and `.gitignore`. They are not needed to use the repository.

Superseded handoffs: [17 December](HANDOFF-bend.md), [strict](HANDOFF-strict.md), [balance](HANDOFF-balance.md), [wheels](HANDOFF-wheels.md), [63 rows](HANDOFF-63.md), [88 rows](HANDOFF-88.md), [390 rows](HANDOFF-390.md), [25 completions](HANDOFF-25.md).
