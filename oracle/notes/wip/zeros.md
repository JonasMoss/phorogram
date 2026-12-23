# Zeros: both bounds for the counts on grids (upper bound for α < 2, lower bound for all zeros)
Files: `oracle/lean/GridH1/Zero*.lean` (upper bound), `oracle/lean/GridH1/Spot*.lean` (lower bound and the two-sided theorem).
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
- Constants: the lower bound depends on one interval [A,B] and is not explicit.
## Lower bound (Lean, same axioms)
For n^{1/3} ≤ G ≤ n^{3/4}, f an `H1Density` that is not constant, no condition on the zeros:
- `grid_lower_probability_all` (SpotOrder): for δ > 0 there is c > 0 with P(gridMinOf f G < c n^{4/15} G^{1/5}) ≤ δ for large n, all G.
- `grid_lower_mean` (SpotOrder): c n^{4/15} G^{1/5} ≤ ∫ gridMinOf f G for large n, all G.
- `grid_count_order_zero` (SpotOrder): with `PowerZero` at each zero, both means have the order n^{4/15} G^{1/5}. It contains `grid_count_order`.
Proof: `strip_spot` gives [A,B] with 0 < A, B < 1, f ≥ lo there, f' close to a ≠ 0. Outside [A,B] only the total loss is used.
- SpotClock: F on [A,B], linear outside. So the walks have a clock on the whole grid.
- SpotChain, SpotCharge: a chain in [A,B] gets a jump from 0 to its first knot, weight 1/((G+1)(n+1)), and one from its last knot to G.
  The cost of the jumps is log(2(G+1)(n+1)) in total, small against n^{1/3} ≤ n^{4/15} G^{1/5}.
- SpotCount: a.s. no F(X_i) is the time of a grid point, so counts in space and in time agree also where f = 0.
- SpotLevels: k₁ scales are given away, k₁ for each bin. The other levels cost ε n^{4/15} G^{1/5} + C L³ K (`cov_shell_dens` with a = ρ = 1).
- SpotPath, SpotLower, SpotOrder: the bound on one sample, in probability for G ≥ D n^{1/3}, and with `lower_small` for all G.
