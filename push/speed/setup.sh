set -eu
# Run in a scratch copy of fast/ after prepare.sh.
mkdir -p quick
cp v3/opt.so v3/check.so quick/
python3 tables.py 18 144
python3 boundary.py 18
python3 ../speed/configure.py
