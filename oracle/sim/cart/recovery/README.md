# Recovering the long-root CART work

Start with [the research handoff](../paired/README.md). For the last calculation see [section 8 of the reconstructed note](snapshot/oracle/notes/cart-propagation.md.txt), [the driver](snapshot/oracle/sim/cart/gate/propagate_long.py.txt) and [the conditional Lean implication](snapshot/oracle/lean/HaarRisk/CartRanges.lean.txt).

This snapshot was reconstructed from saved file writes, edits, diffs and program output after access to the checkout failed. It contains 140 files, including 24 Lean modules, an axiom checklist, 40 research notes, 18 CSV tables, scripts and tests. The original local commits may still exist elsewhere. The [69 commit prefixes](../paired/commits.tsv) can help identify them.

## Restore in a separate directory

From the root of this PR checkout with Node.js 18 or later, run

~~~sh
node oracle/sim/cart/recovery/restore.js
node oracle/sim/cart/recovery/restore.js ../cart-recovered
~~~

The first command verifies the [manifest](manifest.tsv). The second also writes the files with their original paths under a new directory. It refuses an existing destination. The snapshot uses a final `.txt` suffix to keep the reconstructed files out of builds, test discovery and live notes. The restore script removes that suffix and leaves out incomplete fragments.

If the old checkout survives, preserve it on a separate branch and compare against `d530ec2` first. Otherwise use a clean worktree at [the pushed checkpoint](https://github.com/JonasMoss/phorogram/commit/da89981bb6ccfd8eef799d5a9dde814c12f1f89f) as a starting point. The snapshot relies on unchanged files there. The following commands prepare a comparison without overwriting either copy.

~~~sh
git worktree add --detach ../cart-base da89981bb6ccfd8eef799d5a9dde814c12f1f89f
git diff --no-index ../cart-base/oracle/notes/cart-status.md ../cart-recovered/oracle/notes/cart-status.md
~~~

After reviewing and bringing the recovered files into a disposable copy of that worktree, check the long-root calculation from its root. This part does not need the missing witness tables.

~~~sh
(cd oracle/sim/cart/gate && python3 -B -m unittest test_witness_price test_propagate)
python3 -B oracle/sim/cart/gate/propagate_long.py
awk '/^import HaarRisk\.Cart/ {print $2}' oracle/lean/CartCheck.lean | xargs lake build
lake env lean oracle/lean/CartCheck.lean
~~~

## How much survived

The manifest records the Git blob ID of each recovered file. For 24 files the content also matches an abbreviated blob ID from an earlier diff. Those prefixes identify historical versions and do not establish that they were the last versions. Some edits may be missing or out of order. The axiom checklist was regenerated from the original imports and checks plus the recovered public theorem names. Some tables were reassembled from separately printed rows or columns. No Lean build, Python tests or C++ runs were possible on the reconstruction.

Nine known data files under `oracle/sim/cart/` still lack complete copies. The [fragments](fragments/) are for comparison only. Their numbers may come from different runs.

| Original path | What survived |
|---|---|
| `branch/anchor.csv` | First and last three rows |
| `branch/sweep.csv.gz`, `branch/tail.csv.gz` | No complete archives |
| `gate/integral.csv` | Eight columns for all 26 rows and four full rows |
| `gate/joint.csv` | First four and last six data rows |
| `gate/pilot.csv` | First 14 data rows |
| `gate/winner.csv` | 28 rows from two paths |
| `gate/witness_locations.csv`, `gate/witness_mass.csv` | Samples from intermediate runs |

Only part of `gate/enclose_four.md` survived. Its [Python calculation](snapshot/oracle/sim/cart/gate/enclose_four.py.txt) is in the snapshot. Other files may have left no trace. Restore or regenerate the missing inputs and review the older links and ledger before integrating any of the notes.
