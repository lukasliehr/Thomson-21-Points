#!/usr/bin/env bash
# Optional proposal generation. Run in a fresh Worldstream exploration copy.
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" LD_LIBRARY_PATH="$HOME/N16/env/py/lib"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export NTHREAD=${NTHREAD:-1} BLOCK=640
bash core/search/setup.sh
cd core/build/search
sed -i '/^group = E\["permutations"\]/a E["envelope"]=json.load(open("../../../core/exterior.json"))["envelope"]' design.py
sed -i 's/for i in range(73):/for i in range(48):/' design.py
bash run.sh design.py band8 8 16 .0075 5:643,6:580,7:611,8:550
bash run.sh emit.py band8
bash run.sh pack.py band8 ../band8.xz 8 .000015 33 .0000000001
export NTHREAD=8
sed -i 's/for i in range(48):/for i in range(49):/' design.py
bash run.sh design.py thin8 8 16 .0075 5:643,7:611,8:559
bash run.sh emit.py thin8
bash run.sh pack.py thin8 ../thin8.xz 8 .00001 34 .0000000001
