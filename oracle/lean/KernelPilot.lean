module

public import KernelPilot.Rule
public import KernelPilot.Second
public import KernelPilot.Fourier

/-! # The Gaussian kernel pilot attains the oracle limit

`TailCounts.Attain` assumes a pilot with error o(n^{-2/3}). Here the Gaussian kernel estimate with
bandwidth n^{-1/3} log(e n) is shown to be one, for densities with f' square integrable and
‖f'(·+h) - f'‖₂ ≤ A|h|^a, 0 < a ≤ 1.

* `Kernel`: the kernel, its L² norm and a moment bound.
* `Bias`: the class `ModulusClass` and the squared bias, at most 4^{a-1} A² b^{2+2a}.
* `Second`: a square integrable second derivative gives the class with a = 1.
* `Risk`: the risk bound `gauss_risk`.
* `Bandwidth`: `pilot_error`, the error at the chosen bandwidth is o(n^{-2/3}).
* `Oracle`: the oracle loss is measurable and at most ∫ f², and measurable near-minimizers exist.
* `Transfer`, `Rule`: `gauss_pilot_transfer` and the data-only rule `gauss_pilot_rule`.
* `Fourier`: the Sobolev class H^{1+a}, 0 < a ≤ 1, defined by the Fourier transform of f', lies in
  `ModulusClass` with an explicit A, and `gauss_pilot_rule_sobolev` is the rule for that class.

The limit of the normalized oracle risk is a hypothesis throughout. -/
