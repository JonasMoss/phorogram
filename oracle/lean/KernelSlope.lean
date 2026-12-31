module

public import KernelSlope.Condition
public import KernelSlope.Cuts
public import KernelSlope.UniformGlobal
public import KernelSlope.OscRates

/-! # Kernel pilots: Corollary 3 of notes/grid-pilots.md

The pilot is the Gaussian kernel estimate with the full reflection at 0 and 1: a normal density at every point
t + 2m and -t + 2m, m in ℤ, for each observation t (`refKernel`, `kernelPilot`).

* `Kernel`: Poisson summation, the estimate is a cosine series with weights e^{-(πkb)²/2}.
* `Series`, `Risk`: `slope_risk`, E ∫₀¹ (g_b' - f')² ≤ 2 `biasSq f b` + 8/(n b³) for all n and b.
  `kernel_slope_consistent`: it tends to zero if b_n → 0 and n b_n³ → ∞.
* `Variation`, `Main`: `variation_le`, `variation_small` for any pilot, and `kernel_variation`, the total
  variation of g_b - f tends to zero in probability. This is the hypothesis of Theorem 1.
* `Blocks`: condition (S), `CondS`. It gives a consistent slope and small total variation.
* `Family`: the noise for all bandwidths of a range. `Maximal`: the bias for all small bandwidths.
* `Condition`: `kernel_condS`, `kernel_condS_data`: (S) for a deterministic bandwidth and for one that is
  chosen from the sample in a range [b₁,b₂]. `kernel_variation_all`: the hypothesis of Theorem 1
  for all b in the range at once. `kernel_tight`: the weaker hypothesis of Theorem 2(b).
* `Cuts`: `kernel_cuts`, on a grid of order n^(1/3) the kernel pilot has the cuts and the count of the
  oracle, for all b in the range at once.

For oracle/notes/ratio-one-general.md, §1, `kernel_uniform_slope` gives a global bound
and uniform interior slope consistency for deterministic b → 0 with n b³ / log n → ∞.
`kernel_global_iff` characterizes convergence on the entire closed interval.
For Lipschitz slopes, `kernel_uniform_rate` bounds the interior error by a constant times
b + √(log n / (n b³)). `kernel_fifth_scaled` checks the scaled condition when b = n^(-1/5).

`kernel_oscillation` proves (1.1) on every fixed interior strip. For bandwidths of order
n^(-1/5), `reflected_rates_one` and `reflected_rates_two` check the slope and oscillation
hypotheses on the polynomial grids in §1.

That cross-validation stays in such a range is proved in `PilotCv`. -/
