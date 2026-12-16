#!/usr/bin/env bash
# Read-only checks of the repository, exported domains and local-test labels.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for manifest in MANIFEST.sha256 DAY.sha256 FRONTIER.sha256 handoff/archives.sha256; do
    sha256sum --quiet -c "$manifest"
    printf 'PASS %s\n' "$manifest"
done
python3 -B handoff/check_inputs.py
python3 -B advance/competitor.py
python3 -B advance/final/frontier.py
python3 -B advance/final/chart.py
python3 -B advance/final/reconstruct.py
python3 -B advance/difficult/labels.py
python3 -B push/core/free.py
echo 'PASS handoff inputs and labellings. Full energy and census replays are separate.'
