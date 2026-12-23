# Zeros: upper bound for the largest count on grids (paused, `oracle/lean/GridH1/Zero*.lean`)
Aim: `Dens f g`, f > 0 on [0,1] off a finite set Z. Near each z, with exponent 0 < α_z < 2: c|x-z|^α ≤ f ≤ C|x-z|^α and
∫_{|x-z|≤r} g² ≤ C r^{2α-1}. Then ∃ C, ∀ n G, n^{1/3} ≤ G ≤ n^{3/4} → ∫ gridMaxOf f G ≤ C n^{4/15} G^{1/5}. D3 (|f'| ≤ C|x-z|^{α-1}) is a corollary.
NOT proved yet. T = n^{1/3}, L = 1+log n. A shell [u,v] has f ~ a, length ≤ ρ, ∫g² ≤ hi a²/ρ; τ³ = n a ρ.
Proved (files check and build, no sorry; `#print axioms` not run yet):
- ZeroLevel, ZeroChain: `level_bound_zero`, m ≤ Z + 3 Σ locLev, E Z ≤ A L, level with the local infimum of f.
- ZeroGood, ZeroQuiet, ZeroCells, ZeroVisited: `good_block`, `block_cells`, `visited_block` (visited cells inside a block of cells).
- ZeroTriples: `triples_split`, `triples_points`. ZeroShare: `Shell`, `rough_few`. ZeroVisits: `block_shell`, `rough_share`.
- ZeroDepths: `shell_visits`, visited rough cells over all depths ≤ V, E V ≤ A(√(τR)+L²); `triples_rough`.
- ZeroNoise: `calm_event`, P ≥ 1-1/n: |N-np|² ≤ 36 L(np+L) for all grid intervals. ZeroCompare: `latticeNoise_mean`, `shell_cheap`.
- ZeroEnergy: `local_curve`, curve of energy E/(lo a) from the minimizer between its first and last knot in the shell.
Unfinished:
- ZeroFull.lean: not on disk, never checked. The full draft is in the last Bash call of this agent's transcript. Statements: `pairs_few` (J.card ≤ 26 h L if
  n ΔF ≤ h L), `pairs_same` (pairs in one cell of depth M, n·width M ≤ 2: ≤ 52 L · #tripleCells), `pairs_direct` (Gρ ≤ τ: J.card ≤ 4(1+hi)√(τR)).
- ZeroShell: for L ≤ τ, on Calm, #rough pairs in a shell ≤ 2ΘV + C L; Θ = 1 if width M < 2 lo a/G, else C L. Cases Gρ < τ; short span; main.
- ZeroEmpty: a minimizer with the largest count and no two adjacent empty bins (`join_lossOf`), so every pair holds an observation.
- ZeroBound: sum over shells and k < K; core |x-z| ≤ r*, n r*^{1+α} ~ L³, by observations; ≤ 2 pairs per border; add n·1(not Calm).
Next step: write ZeroFull.lean from the draft, check it, then ZeroShell.
Sum over shells: √(τR) = n^{4/15}G^{1/5}a^{4/15}ρ^{7/15} + G n^{-1/3}a^{-1/3}ρ^{2/3}. So the general condition is that both sums over shells are finite.
Traps: the interval ends at knots INSIDE the shell, so no bin crosses it and no case of a long bin; the span must satisfy n a·length ≥ L, else count
observations; factor Θ = L only where n a ≤ C G, absorbed by a power of ρ; drop j = 0 (F = 0); α < 2 is needed for ρ^{(2-α)/3}.
α ≥ 2 not started; by hand the range is γ < (4α+10)/(7α+10), larger than in the note. Not checked in Lean.
