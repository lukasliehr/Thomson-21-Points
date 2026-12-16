set -eu
cd cover
tar xf ../census/plantri58.tar.gz plantri58/plantri.c
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../eight.c -o tri8 plantri58/plantri.c
./tri8 -c4 -g 21 41/1000 > stratum.g6
python3 eight.py "$@"
python3 prices.py eight.g6 hull
