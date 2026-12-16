# Optional proposal generation

These scripts fit the pole inequalities from [the proof](../PROOF.md).
They are unnecessary for replay. Use the single-threaded numerical Python
environment on Worldstream. Output is a proposal even if the sampled
margin is large. The proof uses the exported integer factors, the full
boxes, and no search transcript.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B -c 'from cap import fit; fit(.806,.795,12,15,16,7)'
python3 -B pole.py .762 .675 3 11
python3 -B export.py cap0.806_12.npz trial-cap.json
python3 -B export.py pole0.762_0.675_11.npz trial-pole.json
```

The pole search optimizes a target for the three largest products. The
checker tests a weaker, sufficient threshold of .255 for the positive-part
sum over all twenty products. The cut in the individual product is .675.
The check uses different cases for the two resulting chord intervals.
