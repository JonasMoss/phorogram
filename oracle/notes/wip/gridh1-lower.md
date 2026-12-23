# Lower bound for gridMinOf, f in H^1 with inf f > 0 (track gh1, paused)

Files are in `oracle/lean/GridH1/`. Unless noted, each one builds without sorry. `#print axioms` has not been run.

Proved:
- `level_bound_dens` (LevelBound), `max_upper hf (visitBound hf)` (UpperBound, VisitBound): upper bound in mean, G ≤ n^(3/4).
- `strip_event` (StripEvent; GridForce, GridCompete, GridBlock, GridShift, GoodSpot, StripSample): needs only `Dens f g`, f not constant. f may have zeros.
- `safe_of_slope` (SafeSlope), `scale_exists` (Scale), `min_no_empty`, `seq_le_twice` (NoEmpty), `level_tail` (LevelTail), `lower_path`, `dens_markov` (LowerPath).
- `few_bins_loss` (FewLoss): c ≤ m² lossOf f X P for at most m bins. `grid_cheap_all` (Energy): `grid_cheap` for T ≤ G.
- Rewards: Clock, StripHit, Rewards, HalfBins, Charges, ChargeBound, CellSup, FitError, Active, ActiveReward.

Unfinished:
- `lower_coarse` (LowerCoarse.lean): written without sorry; its last check was stopped before it finished, so it is unchecked. Two errors from the check before it (lines 65 and 211) were edited. Statement: PosDens f g lam, f not constant on [0,1], VisitBound f g, δ > 0 give c > 0, D ≥ 1 with, for all large n and all G with D n^(1/3) ≤ G ≤ n^(3/4), P(gridMinOf f G X < c * gridOrder n G) ≤ δ.
- Not written: the same for n^(1/3) ≤ G ≤ D n^(1/3); the bound in mean; `grid_count_order` (H1Density f, f > 0 on [0,1], f ≠ 1 somewhere: c J ≤ E gridMinOf ≤ E gridMaxOf ≤ C J, with J = n^(4/15) G^(1/5)).

Next step: check LowerCoarse. Then small G: `few_bins_loss`, `grid_cheap_all` and Markov give m ≥ c T, `seq_le_twice` passes to the count, and J ≤ √D T. Then the mean from δ = 1/2, then `ext f`, `counts_congr`, `law_ext` and compactness for the final theorem. Last: axioms check and line lengths (HalfBins, Counts, CurveCells, Level, StopCell, StripHit).

Known traps:
- Active now assumes Q ≤ hi n/G instead of Q ≤ n/G. The constant hi is enlarged to at least 2M.
- Energy.lean changed after the last commit. Dependents, also VisitBound, need a rebuild. `grid_cheap` keeps its statement.
- Range G ≤ C n^(3/4) is not covered: VisitBound and `critical_tie` use C = 1.
- Zeros elsewhere: `strip_event` is ready, but C0, Clock, CellSup and VisitBound use the global `PosDens`.
