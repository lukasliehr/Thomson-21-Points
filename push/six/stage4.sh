set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
n=${WORKERS:-3}
python3 tables.py 78 608
python3 boundary.py 78
export TUNE="10=1 5=.01 3=.85 13=-1 9=19 7=.00085 8=.00018 14=.00006"
python3 fast.py r3.g6 r4.g6 0 78 "$n" 90 60 720 980 1200 1 1
