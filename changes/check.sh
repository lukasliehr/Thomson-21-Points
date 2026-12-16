#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
python3 edits.py
cd ../spectral
for a in hole cross; do
    f=../changes/$a
    python3 replay.py --hist hist44.table --rank rank44.table --out "$f-r.g6" "$f.g6"
    python3 label.py gap44 "$f-r.g6" --it 160 210 250 --out "$f-s.g6"
    python3 label.py gap44 "$f-s.g6" --it 360 420 590 --out "$f-z.g6"
done
python3 label.py gap44 sample44-end.g6 --it 360 420 590 --out ../changes/sample-z.g6
