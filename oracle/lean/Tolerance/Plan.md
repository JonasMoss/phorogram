# Lean proof of (L), `oracle/notes/tolerance-general.md`, section 4
Finished, no sorry, standard axioms only. The final statement is `needed_small` in Small.lean. The root file `Tolerance.lean` still has to import `Tolerance.Small`.

1. Net: NetSum, NetTree, NetCount, Net (`net_exists`), and NetFit (`net_fit`, the net for the fitted counts of a sample). The net has weights with sum at most 1 instead of a count.
2. Poisson process: Stop (`stopProd_mean`, `region_mul`), PoissonShift, Pattern (`pattern_exists`, `countWt_mean`, `patWt_mean`), Union (`union_bound`, one variable with mean O(log n) for all curves of the net).
3. Up-crossings: Regions (`exists_steep`, `bad_set`, `good_near`), Steep (`steep_ups`, a constant that depends on f only), Tube (`tube_small`), Levels (`near_many`, `spread_event`).
4. One sample: Local (`gap_path`, `near_count`), Gain (`gain_windows`), Moves (`pattern_gain`).
5. End: Windows (`good_set`, `many_patterns`), Step (`step_det`, `window_step`), Small (`few_bins_small`, `needed_small`).

Differences from the note: the rare time (Lemma 5) and step 2 are not needed, since `tube_small` treats the shifted levels and the small set at once. The constant for the up-crossings in the steep pieces comes from `ups_lower`, `exists_steep` and `ups_piece` on one event of positive probability.

Open: the upper bound (U).
