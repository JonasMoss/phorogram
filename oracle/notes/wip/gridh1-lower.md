# Grid counts for f in H^1 with f > 0 (track gh1, finished)

Files are in `oracle/lean/GridH1/` (not Rare*, Visit*, Zero*). All build without sorry. `#print axioms` gives propext, Classical.choice, Quot.sound for the theorems named here. J = n^(4/15) G^(1/5).

Final statements (CountOrder.lean), for `H1Density f`, f > 0 on [0,1], n^(1/3) ≤ G ≤ n^(3/4):
- `grid_count_order`: f not constant gives c J ≤ E gridMinOf ≤ E gridMaxOf ≤ C J for all large n, uniformly in G.
- `grid_lower_probability`: for each δ > 0 there is c > 0 with P(gridMinOf < c J) ≤ δ for all large n, uniformly in G. c depends on δ.
- `grid_upper_mean`: E gridMaxOf ≤ C J for all n. f constant is allowed.

Parts:
- `level_bound_dens` (LevelBound), `max_upper hf (visitBound hf)` (UpperBound, VisitBound).
- `lower_coarse` (LowerCoarse): lower bound for D n^(1/3) ≤ G ≤ n^(3/4).
- `lower_small` (LowerSmall): lower bound for n^(1/3) ≤ G ≤ D n^(1/3). Needs only `Dens f g`, so f may have zeros.
- `strip_event` (StripEvent): needs only `Dens f g`.

Not covered:
- G ≤ C n^(3/4) with C > 1: VisitBound and `critical_tie` use C = 1.
- f with zeros: `level_bound_dens`, Clock, CellSup and VisitBound use the global `PosDens`.
- One c for all δ (probability tending to one).

The removal of long bins and the estimate on the rare set in the written proof are not used.
