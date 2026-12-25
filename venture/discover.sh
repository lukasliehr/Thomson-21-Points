#!/usr/bin/env bash
# Optional numerical proposal. Use a fresh project-specific Worldstream directory.
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" LD_LIBRARY_PATH="$HOME/N16/env/py/lib"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export BLOCK=640 NTHREAD=1
bash core/search/setup.sh
cd core/build/search
sed -i '/^group = E\["permutations"\]/a E["envelope"]=json.load(open("../../../flux/live.json"))["envelope"]' design.py
sed -i 's/for i in range(73):/for i in range(47):/' design.py
bash run.sh design.py narrow8 8 16 .008 5:641,7:609,8:559
REPAIR=2 bash run.sh emit.py narrow8
bash run.sh pack.py narrow8 ../narrow8.xz 8 .000007 35 .0000000001
export NTHREAD=8
cp ../../../venture/search/{degree.py,extract.py} .
bash run.sh degree.py stage10 10 16 .0052 5:644,7:613
bash run.sh extract.py stage10 direct10 3 1e-14
