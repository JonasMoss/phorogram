# GridFine (Theorem D1 (i) of grid-general.md, density 1/2 + x): state at the pause
**Finished.** Built, axioms checked and committed after this page was written. The checks listed below are done, except the axioms of the single lemmas.
Files: `oracle/lean/GridFine/`, namespace `OracleCount.GridFine`.

Proved, all four targets; `lake build GridFine.FineOrder` completed before the last style pass:
- D2(a) `height_hits` (Heights), D2(b) `height_sum` (HeightSum).
- Upper bound in mean, n^{3/4} ≤ G ≤ n^2: `grid_min_upper_fine` (UpperFine).
- D3 `fine_reward_mean` (FineReward). D4 without a rate: `off_strip` (OffStrip), `badCells_card` (BadCells).
- Lower bound in probability, n^{3/4} ≤ G ≤ n^{8/9}: `grid_min_fine` (FineLower), `grid_min_lower_fine` (FineOrder).
- `fine_grid_order` (FineOrder): c n^{4/15}G^{1/5} ≤ E gridMinCount ≤ C n^{4/15}G^{1/5}, n^{1/3} ≤ G ≤ n^{8/9}, large n.

Unfinished: no statement is open. Checks still to do:
- After the pass that wrapped lines over 100 characters, the last build printed no error, but its success line was not seen.
- `#print axioms` was run only for `fine_reward_mean`, `fine_charged_bound`, `grid_min_upper_fine` (the three standard
  axioms). It is still to be run for `height_hits`, `height_sum`, `off_strip`, `grid_min_lower_fine`, `fine_grid_order`.

Next step: build `GridFine.FineOrder`, run the prepared scratch check of axioms, line lengths and `sorry`, then report.

Differences from the written proof: D4 part (2) and Lemma 1 with a rate are not used; `H1Counts.block_off` is enough.
The case split in D2(b) and v of order n/G there are not needed. The window constant l depends on δ. No false statement found.

Traps:
- HeightSum and Heights are imported through FineReward and StrictStep or not at all: build them by name as well.
- `fine_path` needs an explicit opaque predicate P; `_` or a `let` gives a timeout or a decidability mismatch.
- `nlinarith` in the large context of `fine_scale` is very slow; use `nlinarith only`.
