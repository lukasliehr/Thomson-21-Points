set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for d in 8 7;do
for tune in '5=.018 3=.145' '5=.035 3=.2 1=.22 2=.62 9=9';do
 export TUNE="10=1 $tune"
 for trial in '16 5 25 0' '22 6 35 12' '26 6 54 18' '36 12 74 40'; do
 python3 -B v3/fast.py "ten$d.g6" "short$d.g6" 500 18 5 $trial 0 1 1
 done
done
done
