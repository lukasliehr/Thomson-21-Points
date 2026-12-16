#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -x "$HOME/N16/env/py/bin/g++" ]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
bash prepare.sh
bash sample.sh "$@"
for d in 7 8; do python3 -B aggregate.py --output "sample-job-$d" --source "ten$d.g6" --chunk 64; done
bash more_checks.sh
