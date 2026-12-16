# Reproducing numerical proposals

This directory is optional. The exact replay in the parent directory is self-contained and reads the compressed witnesses. Discovery used the N18-style symmetry reduction and Newton repair with the [N15 solver](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference). Use revision dfd99ebf0dd46cd001c20d7a79033d0934b56c69 and Python 3.12 with NumPy, SciPy and gmpy2. The commands below run on Linux with GCC. The final numeric argument of a solver command is the number of threads for Cholesky. A value above one requires a conda OpenBLAS with libopenblasp*.so. Use one on other hosts.

~~~sh
python3 setup.py /path/to/Thomson-15-Points/Certificates/Reference
make -C ref/reduction/day/solver CXX=g++
bash run.sh polish.py build
g++ -O3 -march=native -ffast-math -std=c++17 -shared -fPIC jac.cpp -o jac.so

bash run.sh central.py eight12 120 8 full 11 .0010 2
python3 pack.py eight12 centered.xz 8 .000001 36 .0000000001

bash run.sh trial.py newp7 85 6 full 10 .00070 4
python3 pack.py newp7 candidate.xz 4 .000003 32 .00000000001

bash run.sh central.py u5 100 6 shape5 10 .0019 1
python3 pack.py u5 shape5.xz 8 .0000005 40 .0000000001
bash run.sh central.py u6 100 6 shape6 10 .0019 1
python3 pack.py u6 shape6.xz 8 .0000008 36 .0000000001
~~~

The profile names select the fixed per-pair input files in the parent directory and supersede the placeholder half-width 100. The search emits each accepted raw witness before orbit compression and a small outward widening to absorb rounded centers. Filenames in these examples leave new proposals in this directory. To test them against the exact entry criteria, copy the checker scripts and point tables into a separate directory alongside the proposals and invoke verify.py there. Different BLAS implementations may give different proposals. The original order-eight numerical solve stopped when its floating-point Cholesky failed. The saved earlier iterate, after repair, gives the rigorous result. The stopping status has no role in the bound.

The 8-fold label action at the exchange reference reduces the degree-eight solve to a 12,731-variable dense system after local elimination. The numerical solver run used roughly 620 seconds of wall time for the iterations on a very busy server, followed by three repair steps. The degree-six profile solves use matrices of order about 6,560. This cost favors applying these bounds to entire neighborhoods after cheaper tests.
