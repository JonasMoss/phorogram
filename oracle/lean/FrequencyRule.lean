module

public import FrequencyRule.Rule

/-! # A penalized histogram with the oracle's constant

`penalized_sharp` (Rule): one rule computed from the sample minimizes ∫ h² - 2 ∫ h dF_n + Λ · (energy
of h at the frequencies above m) over the histograms with bins of bounded length. For every density
f in H¹[0,1], n^{2/3} times its risk tends to C ∫ (f |f'|)^{2/3}, the limit of the oracle.
`freq_fits` and `low_fits` (Main): the upper bound holds for all minimizers at once, and also for
the penalty alone. The number m is chosen by cross-validation of the cosine series (Choice). -/
