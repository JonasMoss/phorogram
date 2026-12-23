# Zeros: upper bound for the largest count on grids (done for α < 2, `oracle/lean/GridH1/Zero*.lean`)
Proved in Lean, no sorry, axioms propext, Classical.choice, Quot.sound. T = n^{1/3}, L = 1+log n.
- `grid_upper_zero` (ZeroOrder): f an `H1Density`, each zero z of f in [0,1] satisfies `PowerZero`, C₀ > 0. Then ∃ C, for all n, G with
  n^{1/3} ≤ G ≤ C₀ n^{3/4}: ∫ gridMaxOf f G ≤ C n^{4/15} G^{1/5}. `PowerZero`: for some 0 < α < 2, c|x-z|^α ≤ f ≤ C|x-z|^α near z and
  ∫_{|x-z|≤r} f'² ≤ C r^{2α-1} for small r. The zero set is not assumed finite. If f has no zero there is no condition.
- `grid_upper_power` (ZeroOrder): D3 with 1/2 < α < 2 and |f'| ≤ C|x-z|^{α-1}. `max_upper_zero` (ZeroBound): the same for `Dens f g`.
Map: ZeroLevel, ZeroChain (`level_bound_zero`). ZeroGood to ZeroVisits, ZeroDepths (visited cells in a shell). ZeroNoise, ZeroCompare,
ZeroEnergy (energy between the first and last knot in the shell). ZeroFull, ZeroShell (level sum in a shell). ZeroEmpty (minimizer with the
largest count and an observation in every pair). ZeroCov (`Cov`, `cov_shell`, join, few observations). ZeroPower (powers of r). ZeroPoint,
ZeroBound (geometric sum at a zero down to distance 1/n, compactness, final bound).
Not in Lean:
- One shell costs n^{4/15}G^{1/5}a^{4/15}ρ^{7/15} + G n^{-1/3}a^{-1/3}ρ^{2/3} (f ~ a, length ρ), up to logs. So a general condition
  should be that both sums over the shells are finite.
- α ≥ 2: by hand G = n^γ with γ < (4α+10)/(7α+10), larger than γ_α in grid-general.md. Not started in Lean.
- Lower bound with zeros: `lower_small` allows zeros. `lower_coarse` uses f ≥ lam on all of [0,1] and would have to be made local.
