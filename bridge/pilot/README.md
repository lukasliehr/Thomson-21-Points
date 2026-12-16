# Labelled SDP pilot

These optional search programs assess how a familiar three-point relaxation behaves on the near-candidate graph. Neither pilot is used by the proof in the parent directory.

The graph and its four automorphisms come from the earlier 17–32 study. Each of the 210 labelled intervals is the intersection of its graph interval with the radius below about the product in graph.json rounded to 12 places. Edges have interval [.43,.80], nonedges [−1,.43]. Each pair gets the additional polynomial −c(t−center)² with rounded coefficients. The logs show primal and dual differences from 167.64162239927044.

| Triple degree | Zonal degree | Radius | c | Result |
|---:|---:|---:|---:|---|
| 4 | 8 | .040 | .0004 | Numerical dual short by .000913 |
| 6 | 10 | .085 | .0002 | Exported lower bound 167.641577516772086253 |

For degree six the dense system has order 12,746 after local elimination. After 79 steps, the numerical Cholesky factorization failed. Three repair steps on the best earlier dual gave a certificate accepted by the N15 exact checker with the displayed value. This falls short by about .00004488. Small numerical primal-dual gaps suggest that higher degree or stronger constraints may be needed. No impossibility claim follows. The large nonclosing certificate is omitted from this compact study.

## Reproduction on a Linux host

Use the [N15 checkout](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69), revision dfd99ebf0dd46cd001c20d7a79033d0934b56c69. The scripts adapt the N18 bridge search and use N15's numerical solver and separate rational checker. Python 3.12 with NumPy, SciPy, gmpy2 and python-flint was used. The C++ builds only propose witnesses. The optional last argument above one requires a conda OpenBLAS with libopenblasp*.so. Change it to one for single-threaded BLAS on other hosts.

~~~sh
python3 setup.py /path/to/Thomson-15-Points/Certificates/Reference
make -C ref/reduction/day/solver CXX=g++
bash run.sh polish.py build
g++ -O3 -march=native -ffast-math -std=c++17 -shared -fPIC jac.cpp -o jac.so
bash run.sh sweep.py tight 40 4 full 8 .0004 2
bash run.sh sweep.py med 85 6 full 10 .0002 3
~~~

Set DRY=1 for a model build only. Numerical stopping and the last digits of regenerated bounds can depend on BLAS and hardware.
