module

public import FrequencyRule.Rule
public import FrequencyRule.FreeRule

/-! # A penalized histogram with the oracle's constant

`penalized_sharp` (Rule): one rule computed from the sample minimizes ∫ h² - 2 ∫ h dF_n + Λ · (energy
of h at the frequencies above m) over the histograms with bins of bounded length. For every density
f in H¹[0,1], n^{2/3} times its risk tends to C ∫ (f |f'|)^{2/3}, the limit of the oracle.
`freq_fits` and `low_fits` (Main): the upper bound holds for all minimizers at once, and also for
the penalty alone. The number m is chosen by cross-validation of the cosine series (Choice).

Without any bound on the bins: `free_sharp` and `free_cv_sharp` (FreeRule), `free_fits`, `free_bound`
and `free_cv_fits` (FreeMain). For a fixed Λ ≥ 8 the limit is at most (1 + 8/Λ) times that of the
oracle plus K/Λ, where K depends on f. -/
