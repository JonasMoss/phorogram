# Lean proof of (L), `oracle/notes/tolerance-general.md`, section 4
Finished, no sorry, standard axioms only. The final statement is `needed_small` in Small.lean. The root file `Tolerance.lean` still has to import `Tolerance.Small`.

1. Net: NetSum, NetTree, NetCount, Net (`net_exists`), and NetFit (`net_fit`, the net for the fitted counts of a sample). The net has weights with sum at most 1 instead of a count.
2. Poisson process: Stop (`stopProd_mean`, `region_mul`), PoissonShift, Pattern (`pattern_exists`, `countWt_mean`, `patWt_mean`), Union (`union_bound`, one variable with mean O(log n) for all curves of the net).
3. Up-crossings: Regions (`exists_steep`, `bad_set`, `good_near`), Steep (`steep_ups`, a constant that depends on f only), Tube (`tube_small`), Levels (`near_many`, `spread_event`).
4. One sample: Local (`gap_path`, `near_count`), Gain (`gain_windows`), Moves (`pattern_gain`).
5. End: Windows (`good_set`, `many_patterns`), Step (`step_det`, `window_step`), Small (`few_bins_small`, `needed_small`).

Differences from the note: the rare time (Lemma 5) and step 2 are not needed, since `tube_small` treats the shifted levels and the small set at once. The constant for the up-crossings in the steep pieces comes from `ups_lower`, `exists_steep` and `ups_piece` on one event of positive probability.

The upper bound (U) is finished too, see the next section.

# Plan for (U), note section 5
Finished as version (b), for all of H^1, no sorry, standard axioms only. The final statement is `needed_small_order` in Order.lean, with both bounds. The root file `Tolerance.lean` still has to import `Tolerance.Order`.

Files: RareStep, RareTwice, RareEvent, RareAll (`wide_rare`), WideWindow, WideGood, WideVisit (`wide_visit`), TreeTally (`tree_tally`), CalmThin (`calm_thin`), CalmCells (`rough_knots`), CalmCount (`thin_count`), CalmScales, CalmMean (`few_mean`), Order (`needed_upper`, `needed_small_order`). Together about 2400 lines.

Open: one constant K for all δ. The plan as it was before the work follows. The part n^(2/3) did not need `budget_tight` in the end.

Target: for every δ > 0 there is K with `leastBins f X (τ n) ≤ K min((n/τ n)^(1/5), n^(2/3))` with probability at least 1 - δ for large n. K depends on δ, because the visited cells are bounded in the mean and Markov's inequality is used at the end.

Common part, for (a) and (b), about 900 lines. The exponent b of the bound for visited cells of a set of share μ is a parameter, with 3b > 1/2 for f' in L^2.

1. Cells: final cells with width^2 ∫ (f')^2 ≤ h^3 instead of the rule of `Fine`, shares min(1, C 8^-m), their sum. 200 lines.
2. Observations in cells of depth N next to 1/n: the sum of N_J over visited cells is at most Z + C nodes, from `dens_envelope` as in `rare_leaves_at`. 120 lines.
3. The new partition: merge inside fine cells and merge adjacent empty bins, a partition with the least number of bins among all these. Loss and number of bins. 250 lines.
4. End: choice of h, means, Markov, the part n^(2/3) from `budget_tight`, `needed_small_order`. 330 lines.

(a) f' in L^p with p > 8/3: the common part with b = 1/8 from `visited_in`, plus the shares for L^p (Jensen), 80 lines. Total about 1000.

(b) all of H^1: the common part, plus Lemma 1(b) with an exponent above 1/6.

5. One more step of the chain with the variance bound min(μ, C μ^(33/200) w) and ε ≤ μ^(39/50) in place of ε^2 ≤ μ. Gives the exponent 11/50. The arithmetic, the chain, one path, all sets, the envelope. 550 lines.
6. The same for samples, one window, quiet cells and visited cells: `rare_window` and `node_factor` with 11/50, then `good_energy` and `visited_scales` of `GridH1` with the final exponent 17/100.

Total for (b) about 1900 lines, below 2500. So (b) is done directly.
