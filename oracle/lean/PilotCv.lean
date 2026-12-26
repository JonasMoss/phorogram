module

public import PilotCv.Kernel
public import PilotCv.Select
public import PilotCv.Range
public import PilotCv.Slope
public import PilotCv.Main

/-! # The kernel pilot with a cross-validated bandwidth

Proposition 5(b) of notes/one-rule.md in probability, and with it Corollary 3 of notes/grid-pilots.md
without a hypothesis on the bandwidth. The pilot is `kernelPilot b X` of `KernelSlope`: the Gaussian
kernel estimate reflected at 0 and 1. The bandwidth minimizes the least-squares criterion `cvCrit`
over 1, 1/2, 1/4, …, 2^{-⌊log₂ n⌋}, which is the grid of the note and of `KernelCv`. The results hold
for all minimizers at once (`CvMin`), so no rule for ties is needed.

* `Kernel`: the reflected kernel is a `GoodKernel`, so the second moment bounds of `GeneralPilot`
  apply. The risk is at least c/(nb) - C/n, at least κ b⁴ if f is not uniform, and at most
  b² ρ(b) + 4/(nb) with ρ(b) → 0.
* `Select`: `cv_size`, loss plus risk of all minimizers is at most μ_n = o(n^{-2/3}) with probability
  tending to one. This needs Markov's inequality only. `cv_loss`: the loss alone.
* `Range`: `cv_range`, all minimizers lie in [b₁,b₂] with b₂ → 0 and n b₁³ → ∞, for f not uniform.
  `cv_lower`: the lower end for every f.
* `Slope`: `cv_condS`, condition (S) for every f in H¹[0,1]. For the uniform density b₂ → 0 is not
  available, but there the slope has no bias.
* `Main`: `cv_slopeConsistent`, `cv_cuts`, `cv_limit`, `cv_coarse` on grids of order at most n^(1/3),
  and `cv_upper`, `cv_vs_oracle` for n^(1/3) ≤ G ≤ E n^(3/4). Only `cv_range`, `cv_cuts` and
  `cv_vs_oracle` exclude the uniform density.

The rate O(n^{-D}) for the exceptional probability in the note is not proved here. -/
