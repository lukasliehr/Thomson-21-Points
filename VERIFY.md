# Verification guide

[PROOF.md](PROOF.md) contains the argument. This file explains how to run the programs.

## Run

~~~bash
WORKERS=8 bash check.sh                  # everything
WORKERS=8 bash check.sh census           # Parts 1 and 2: minimizers, enumeration, 25 completions
WORKERS=8 bash check.sh reductions       # Parts 3 to 5: from 25 completions to 50 boxes, local theorems about P and Z
WORKERS=8 bash check.sh last             # Steps 5.7 and 6: nine balls, 19 cells, coverage, description of the minimizer
~~~

The three parts are independent of each other and may run at the same time. Each one reads the results of the previous part from tracked files, and the previous part checks exactly these files.

| Part | Last line of a successful run | Time on the shared server |
|---|---|---|
| census | `PASS discrete reduction with stored vectors. 25 completion families remain, including the candidate.` | about 20 minutes with 6 workers |
| reductions | `PASS quantitative lower bound.` and a note | about 90 minutes with 6 workers |
| last | `ALL PASS: 58 of 58 checks` and the description of the minimizer | about 20 minutes with 4 workers |

`check.sh` stops at the first error and prints `== PASS part` after each part. A checksum or a log alone proves nothing: the evidence is the mathematical argument together with the checks of coverage and of the inequalities.

The part `reductions` also runs results that the proof does not need (see [LEAN.md](LEAN.md), Section 7). Its last message still says that global optimality is open. That is the state of 17 December, before the last step.

## Environment

Linux on x86-64, little-endian, Bash, GNU tools, and a C++20 compiler with 128-bit integers. The kernels with double precision intervals assume IEEE arithmetic, the build scripts set the required options. Python assertions must be on.

| Component | Tested version |
|---|---|
| GCC | 15.3.0 (`gcc`, `g++`) |
| Python | 3.12.16 |
| python-flint, numpy, gmpy2 | 0.8.0, 2.5.5, 2.3.2, see [requirements.txt](requirements.txt) |

~~~bash
python3.12 -m venv .venv && source .venv/bin/activate && python -m pip install -r requirements.txt
~~~

[environment.txt](environment.txt) lists the complete environment of the recorded runs. On Worldstream it is `~/N16/env/py`, which the scripts find by themselves. The interval tables of Parts 3 and 4 are compared with fixed hashes. Another version of python-flint may round a last digit differently, and the replay would then stop at `continuum/kernel.py` although
nothing is wrong with the argument.

Use a writable copy of the repository. The part `reductions` writes its tables and compiled kernels (about 450 MB) into ignored `build` folders, `census` works in a temporary copy below `$TMPDIR` or `$HOME`. Allow 1.2 GB of memory per worker for `last` and 5 GB of disk space.

## Two ways to check the census

`bash check.sh census` reads one stored integer vector for each of 256,386 triangulations. The older `bash advance/replay.sh` produces these vectors again with a floating-point optimizer. That needs AVX-512, and on another processor the lists of remaining triangulations can differ from the recorded ones, which stops the replay.
Both ways use the same integer comparison and the same enumeration by plantri.

## Smaller checks

~~~bash
python3 -B theorem/minimizer.py                  # coordinates, symmetries, hull and energy of the minimizer, below one second
python3 -B fourpoint/verify_rows.py              # the 50 boxes agree with the earlier stage
python3 -B fourpoint/verify_cover.py             # the cells cover the 50 boxes
python3 -B fourpoint/verify_cells.py 1rr-a       # one cell, a few minutes
python3 -B fourpoint/tball/base_boxes.py centre=V1
bash replay.sh local                             # local theorem, exchange point, symmetry group
~~~

## Recorded runs

On 25 December 2026 the repository was cloned into an empty directory on Worldstream, with a home directory that contained nothing but the link to the environment, and every stage was run from the clone. The logs are in [verification/](verification/README.md).
