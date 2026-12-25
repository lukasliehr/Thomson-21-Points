# Working on this repository

The computer-assisted proof is complete. Open are an independent review and the verification in Lean.

* Start with [README.md](README.md), then [AnalyticArguments/README.md](AnalyticArguments/README.md). For Lean read [LeanCode/README.md](LeanCode/README.md).
* The proof consists of numbered steps. The texts in `AnalyticArguments` and the programs in `Certificates` use the same numbers. If you change one of them, change the other one as well.
* Lukas wants a small rigorous proof that can be verified in less than one day of computation. Prefer a simpler argument or a smaller certificate to a more general program.
* Do all compilation and all long computations on Worldstream via `ssh worldstream`, in a scratch directory of this project. Other people and projects use the machine. The environment `~/N16/env/py` there has Python 3.12, the packages of `Certificates/requirements.txt` and g++. Put its `bin` folder first in `PATH`.
* Keep numerical results and proposals apart from checked statements. A statement is checked if a program of `Certificates` has verified it with assertions, or if its proof is written in `AnalyticArguments`.
* The files listed in `Certificates/SHA256SUMS` are the inputs and programs of the verification. If you change one of them, run the affected parts of `bash check.sh` again, update `SHA256SUMS` with `bash Certificates/checksums.sh`, and store the new logs.
* The search programs, earlier notes and logs are in the history at commit `4085761`.
