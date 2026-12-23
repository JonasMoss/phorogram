module

public import KernelCv.Kernels

/-! # One rule for every density in H¹(ℝ), and its pilot on [0,∞)

`line_cv_rule` (Rule): fit the histogram to a kernel estimate from the same sample, with width
2^{-j} chosen by least-squares cross-validation. For every density f in H¹(ℝ), n^{2/3} times its
risk tends to C ∫ (f |f'|)^{2/3}, and the mean excess over the oracle is o(n^{-2/3}).
`gauss_cv_rule` (Kernels) is the case of the normal kernel. `line_cv_pilot` (Line) and
`half_cv_pilot` (Half): the estimate has risk o(n^{-2/3}) on ℝ, and on [0,∞) with the kernel
reflected at 0, also if f(0) > 0.

* `Moment`, `Pairs`, `Expand`, `Select`: selection by cross-validation over a σ-finite measure.
* `Schur`, `Bias`: kernels in L², and the squared bias o(b²).
* `Rate`: the risk of the selected estimate for any family of kernels with these two bounds. -/
