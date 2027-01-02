module

public import SlopeNeeded.Iff

/-! # A sharp histogram knows the slope

A histogram rule needs no pilot as a step of the computation. But every sharp rule acts as if it had
one, and the slope of this pilot is right where f' ≠ 0. Slopes are taken from compact sets of L²[0,1],
or are tight. Without such a condition this is false: every histogram is the best one for its own slope.

`slope_needed`: with high probability no histogram is within c n^{-2/3} of the best one both for f' and
for a slope of a compact set that differs from f' by δ on a part of {f' ≠ 0} of measure η.
`needed`, `needed_risk`: if a rule fits to a slope and is sharp, or attains the oracle's constant in the
mean, then the slope tends to f' in measure on {f' ≠ 0}, in probability.
`slope_iff`: for f' ≠ 0 almost everywhere, fits to a tight slope with a slowly growing bound on the bins
are sharp if and only if the slope is consistent in L², in probability.
`hindsight`: for every sharp rule, the slope in a compact set (with f' in it) for which its histogram is
best tends to f' in measure on {f' ≠ 0}, in probability.

The proof: `Win.gain` says that in a window where the path of the sample oscillates between two
parabolas every partition can be improved, for f' or for the other slope. `window_law`: such windows are
frequent. `long_gain`: a bin that is too long can be improved for f'. `local_needed`: all slopes near one
slope. -/
