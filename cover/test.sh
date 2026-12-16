set -eu
cd cover
python3 pilot.py
g++ -O3 -march=native -std=c++20 -shared -fPIC ../hinges/face.cpp -o grid.so
python3 -u pilot_check.py
g++ -O3 -march=native -std=c++20 -shared -fPIC grid.cpp -o regions.so
python3 prices.py
