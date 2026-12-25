# Replay from clean clones, 25 December 2026

Every stage of [../PROOF.md](../PROOF.md) was run on Worldstream from a fresh clone of this repository. Each group had its own clone and a home directory that contained nothing but a link to the environment ([../environment.txt](../environment.txt)), so a hidden dependence on other folders of the server would have failed.
All commands ended with exit status 0, and no tracked file was changed by a run.

| Log | Covers in PROOF.md | Commands | Lines with PASS | Time |
|---|---|---|---:|---:|
| [census](census.log.xz) | Parts 1 and 2 with the stored vectors, no optimizer | `bash check.sh census` | 544 | 18 min |
| [optimizer](optimizer.log.xz) | Parts 1 and 2 with the vectors of step 2.4 produced anew | `bash advance/replay.sh` | 542 | 44 min |
| [local](local.log.xz) | Local theorems about $P$ and $Z$ (5.1 to 5.4), Part 3 up to the 390 rows | `bash check21.sh new` | 94 | 33 min |
| [rows63](rows63.log.xz) | Part 3 from 390 to 63 rows | `bash coupled/replay.sh new`<br>`bash joint/replay.sh extension` | 397 | 39 min |
| [core](core.log.xz) | Refined boxes (4.1 to 4.4), annulus about $Z$ (5.5) | `bash core/replay.sh extension` | 90 | 11 min |
| [rows56](rows56.log.xz) | Step 4.6 and the first stages of 4.7 and 4.8 | `bash strict/replay.sh rebuild` | 94 | 46 min |
| [flux](flux.log.xz) | Step 4.5 | `bash flux/replay.sh extension` | 75 | 2 min |
| [rows50](rows50.log.xz) | Steps 4.7 to 4.10 | `bash bend/replay.sh rebuild` | 48 | 45 min |
| [last](last.log.xz) | Steps 5.7 and 6, description of the minimizer | `bash check.sh last` | 61 | 22 min |

The groups ran at the same time with 2 to 8 workers each and low priority on a fully loaded server. `optimizer`, `local`, `rows63`, `core`, `flux`, `rows56` and `rows50` together are the stages of `bend/replay.sh all`. They read only tracked results of each other. The groups `core` and `flux` used the interval tables
that `rows63` and `rows50` had built in their clones. The same two stages had also been started at the end of `rows63` and `rows50`. These duplicates were stopped by hand, and their unfinished output is cut from the two logs.

**Commits.** The groups `optimizer`, `local`, `rows63`, `core`, `flux`, `rows56` and `rows50` ran at 5118224. After that commit only notes, `fourpoint/`, `theorem/`, `advance/stored/`, `prior/`, `check.sh`, the environment files and this folder were changed, and these groups read none of them.
`last` ran at 9f921fa, which has the complete `fourpoint/` and `theorem/`, and `census` at 47c6583, which has the stored vectors. `git diff --stat COMMIT HEAD` shows the later changes.

The output of the 58 single checks of `last` is in [last-checks.log.xz](last-checks.log.xz).

**Repeat it.** [clean_replay.sh](clean_replay.sh) runs the same groups from any clone. For a single run without clones use `bash check.sh`, see [../VERIFY.md](../VERIFY.md).

In addition, all 256,386 stored vectors were checked with [../advance/stored/check.py](../advance/stored/check.py) directly after the export, and the formula in their note was compared with the integer program on samples (`evaluate.py`).

A replay shows that the programs accept the stored data. It does not replace a review of the mathematics and of the programs.
