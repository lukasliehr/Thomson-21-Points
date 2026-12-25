# Search for the four-point certificates

These programs found the certificates of [../certificates](../certificates). They are not part of the proof. They are kept because a formal verification may need certificates of another shape, for example with other denominators, fewer clusters or other cells.

~~~bash
bash fourpoint/search/setup.sh WORKDIR        # copies the programs, compiles the kernels, writes one settings file per cell
cd WORKDIR/run
bash solve.sh X1 8 cell_Nrr.json > X1.log     # smallest cell, 262 seconds with the original run
~~~

`specs.json` has the settings, the value, the number of steps and the time of every final run. The larger cells need up to 17 GB of memory and one to two hours with 8 to 16 threads. The last line of a log, `RESULT NAME bound-E0 …`, gives the numerical bound minus the energy of the candidate.

| File | Purpose |
|---|---|
| `fam.py` | Settings of a cell: contact pattern, cuts, balls, clusters. Calls the model and the solver |
| `split.py`, `run_split.py` | Model: moments on triples and clusters, matching conditions, rooted and Legendre blocks |
| `snt.py`, `fastnt.py`, `kern.cpp`, `csys.cpp`, `chol.cpp` | Interior-point solver. `base/` has the older solver that they extend |
| `gaps.py`, `wtable.py`, `pseudo.py`, `iso.py`, `autos.py` | Selection of the matching conditions, analysis of undecided runs, symmetries |
| `export_split.py`, `export4q.py`, `packs.py`, `addcell.py`, `finalize.py` | Rounding to rational matrices, exact check, compressed files, manifest |
| `data/` | Cluster lists and selection tables |
| `old/` | Programs of the first half of 24 December |
| `ref/` | Modules of the [15-point project](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/camp) that the programs import. `src-b/tb2.py` (a faster loop) and `exact/certlib.py` (one more weight) are adapted, the others unchanged |
| `build.sh`, `queue.sh`, `stop.sh`, `post3.sh` | Scripts of the original runs with fixed paths |

[../HISTORY.md](../HISTORY.md), Section 8, describes what worked and what did not.
