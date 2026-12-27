# The recovered CART work

The machine holding this work failed on 27 December 2026 before 69 local commits were pushed. The files were rebuilt from saved writes, diffs and output, and are now at their original paths. [The commit list](../paired/commits.tsv) gives the old subjects. Late edits may be missing. The text copies and a checksum list are in the git history at `6a48f93`.

**Checked after the recovery, by an AI agent.** The 24 Lean modules build, and [CartCheck.lean](../../../lean/CartCheck.lean) lists standard axioms only. The 13 Python tests in `gate/` and `branch/` pass. The ten C++ files compile. `propagate_long.py` gives 973821, 1034388 and 1059033 millionths, the same as before the failure. The paper arguments and the long simulations were not checked again.

From the repository root:

~~~sh
awk '/^import HaarRisk\.Cart/ {print $2}' oracle/lean/CartCheck.lean | xargs lake build
lake env lean oracle/lean/CartCheck.lean
(cd oracle/sim/cart/gate && python3 -m unittest test_witness_price test_propagate)
(cd oracle/sim/cart/branch && python3 -m unittest test_check_sweep)
python3 oracle/sim/cart/gate/propagate_long.py
~~~

## Lost files

These have no complete copy. What is left is under [fragments](fragments/), for comparison only. The numbers there may come from different runs.

| Original path | What survived |
|---|---|
| `branch/anchor.csv` | First and last three rows |
| `branch/sweep.csv.gz`, `branch/tail.csv.gz` | No complete archives |
| `gate/integral.csv` | Eight columns for all 26 rows and four full rows |
| `gate/joint.csv` | First four and last six data rows |
| `gate/pilot.csv` | First 14 data rows |
| `gate/winner.csv` | 28 rows from two paths |
| `gate/witness_locations.csv`, `gate/witness_mass.csv` | Samples from intermediate runs |
| `gate/enclose_four.md` | Part of the text. [The calculation](../gate/enclose_four.py) is complete |
