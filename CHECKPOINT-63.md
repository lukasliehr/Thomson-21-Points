# The Thomson problem for 21 points

**Global optimality remains open.** The current computer-assisted reduction gives
\[
 167.6280225723 < E_{\min} < 167.641622399270442.
\]
Every possible global minimizer can be labelled so that it contains the same **54 uncrossed contacts**. They form a 4-connected plane graph with 32 triangles and three quadrilaterals. The only other possible contacts in these labels are the six diagonals of those quadrilaterals.

[**Results and proof**](joint/README.md) · [**Resume the search**](HANDOFF.md) · [**Worldstream replay**](joint/replay.sh)

The proof leaves 63 representatives of exact contact assignments on three selected triangulations from the original 36,356,611. Case 8, index 0 contains the isolated candidate. Using a further relabelling and the local theorems, any competing global minimizer must satisfy one of **four exterior tests** on a common 52-edge graph. The tests include simultaneous restrictions on 24 products. Their exclusion is still needed.

| Task | Starting point |
|---|---|
| Inspect the 54 shared contacts and three diagonal choices | [Common chart](joint/chart.json) · [Proof of the chart](joint/README.md#the-common-plane-graph) |
| Work on the four remaining exterior tests | [Necessary inequalities](joint/README.md#from-63-representatives-to-four-exterior-tests) · [Boxes](joint/events.json) · [Helper](joint/events.py) |
| Continue at an original case and index | [Surviving IDs](joint/live.json) · [Energy endpoints](joint/energy.json) · [Restart a leaf](coupled/SEARCH.md) |
| Check the reductions | [Angle and interpolation proof](coupled/README.md) · [Crossing bounds](prune/RIM.md) · [Local entry](stability/README.md) |
| Replay the work | [First stage](coupled/fresh.log) · [Final extension](joint/extension.log) · [Instructions](HANDOFF.md) |

Use `WORKERS=14 bash joint/replay.sh new` in a fresh Worldstream copy to check the increment from the 390-representative result. Use `all` for the full chain, including the earlier enumeration. The result depends on the geometric arguments, plantri 5.8 and the arithmetic checkers. It needs independent review.

## Earlier stages

The [intermediate reduction](COUPLED.md) leaves 88 representatives, with a maximum common graph of 51 contacts for that list. The [next 25 exclusions](joint/README.md#excluding-the-exceptions) increase that maximum to 54. The [three-family checkpoint](CONTINUOUS.md) and its [handoff](HANDOFF-390.md) describe the incoming 390 representatives. [ADVANCE.md](ADVANCE.md) and its [handoff](HANDOFF-25.md) start from the older census. [Sources](SOURCES.md), [the route](ROUTE.md), [the baseline](BASELINE.md) and [the one-day study](N21-DAY.md) record earlier stages. The top-level `replay.sh` alone covers an older study.
