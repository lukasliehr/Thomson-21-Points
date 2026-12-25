# Optional proposal scripts

Verification needs none of these numerical scripts or their intermediate arrays. The authoritative inputs are the compressed witnesses one directory up and in the two companion folders.

For numerical work on Worldstream start in the repository root with the usual Python environment, one BLAS thread, and the two checker builds described in [the proof](../PROOF.md). Run `bash continuum/build.sh search`. The two additional AVX-512 libraries are numerical only. `FITTER=speed.so` restricts the sampled faces to the current domains before fitting. With no override the proposal uses `fit.so`. Both versions work with squared factors, smoothed minima, a short list of active constraints and limited-memory quasi-Newton steps.

The 25 numerical starting vectors in [starts.xz](starts.xz) come from the earlier Worldstream scratch search in `thomson-n21-20261215/advance/difficult/ref`. The final comparison never reads them. [testfit.py](testfit.py) writes a new set of initial fits under `continuum/build/`. For a quick example in a fresh scratch copy run

~~~bash
python3 -B continuum/search/testfit.py 8
python3 -B continuum/search/grow.py 8
~~~

[grow.py](grow.py) proposes one-sided tests. [focus.py](focus.py) and [nonedge.py](nonedge.py) refine close cases. [treefit.py](treefit.py), [fill.py](fill.py) and [deep.py](deep.py) continue partial binary covers. [sides.py](sides.py), [complete.py](complete.py) and [last.py](last.py) replace difficult subtrees. In case 5, first imposing lower bounds on the surrounding sides and then resolving the small diagonals was more effective than continued bisection of the same low products.

[events.py](events.py), [central.py](central.py) and [tails.py](tails.py) target one change or one extreme product at a time in the central cases. [multiple.py](multiple.py) uses the final family ranges and searches for contradictions on subsets of contact changes. [contactfit.py](contactfit.py), [contacttrees.py](contacttrees.py), [extreme.py](extreme.py) and [retry.py](retry.py) search the exact remaining assignments. A later proposal can change which branches are subsequently tested. Intermediate files, partial logs, search time limits and rejection decisions are specific to a campaign. The proposal scripts are preserved as research material, not as a deterministic recipe for regenerating the archives.

For numerical refinement of a surviving assignment use the latest verified record intervals from `contacts.exact`. An accepted coefficient vector in a nearby leaf can be a better starting point than a fresh global fit. Every complete cover, including a replacement subtree, must be checked again against its actual starting box.

[weak.py](weak.py) handles a further parallel subdivision on five weak links. After the exact-contact passes, run `python3 search/contactfit.py --pack` from `continuum` in the same numerical scratch directory to collect the accepted proposals. [lower.py](lower.py) and [refine_bound.py](refine_bound.py) use intermediate floating arrays for the remaining domains to seek a uniform energy lower bound. The verifier [one directory above](../lower.py) needs only the supplied archive and checked inputs.
