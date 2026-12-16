set -eu
mkdir -p deep
cp tuned.cpp graph.hpp train.py certify.py progress.py divide.py deep/
cd deep
ln -sfn ../cases.g6 .
for f in ../phi192.bin ../err192.bin ../strict.so; do ln -sf "$f" .;done
g++ -std=c++20 -O3 -march=native -ffast-math -funroll-loops -shared -fPIC tuned.cpp -o opt.so
python3 ../tables.py 192 rad
python3 -u progress.py 4 > progress.log
tail -n 4 progress.log
