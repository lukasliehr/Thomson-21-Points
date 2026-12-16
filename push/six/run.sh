set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
n=${WORKERS:-3}
export TUNE="10=1 5=.04 3=.16 9=10"
python3 fast.py all.g6 r1.g6 0 24 "$n" 36 12 74 40 0 1 1
export TUNE="10=1 5=.02 3=.145"
python3 fast.py r1.g6 r2.g6 0 36 "$n" 36 12 180 140 70 1 1
export TUNE="10=1 5=.01 3=.85 13=-1 9=14"
python3 fast.py r2.g6 r3.g6 0 48 "$n" 100 80 350 350 320 1 1
