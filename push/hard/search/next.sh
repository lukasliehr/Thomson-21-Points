set -eu
mkdir -p tune
cp tuned.cpp graph.hpp train.py certify.py more.py divide.py tune/
cd tune
ln -sfn ../cases.g6 .
for f in ../r*.npz ../phi192.bin ../err192.bin ../strict.so; do ln -sf "$f" .;done
g++ -std=c++20 -O3 -march=native -ffast-math -funroll-loops -shared -fPIC tuned.cpp -o opt.so
python3 ../tables.py 192 rad
python3 -u more.py 3 > more.log
tail -n 4 more.log
