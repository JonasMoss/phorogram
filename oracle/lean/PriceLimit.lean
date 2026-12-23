module

public import PriceLimit.FewBins

/-! # The limit of the price of a bin

See `oracle/notes/price-law-lean.md`. The main theorem is `exists_priceLaw` (Law): there is c > 0
such that (P(s) - C) / s^{5/6} tends to c as the price s tends to zero. This is the hypothesis
`PriceLaw c` of the library `PriceLaw`. The value of c is not computed.
`few_bins` (FewBins): the exact constants for few bins, with one c for all densities.

The parts. `exists_sep`, `lemA2` and `lemA3` (Thin, Sandwich): the optimum at a price s against the
free optimum and the cost of thinning contacts. `mrg_blocks` (CutBlocks) and `mrg_stable` (Stable):
this cost on blocks, and its stability. `hat_walk` (Hat, Walk): the function h, local times and
walks. `one_list`, `lists_le` and `wild_le` (OneList, Wild): one list of intervals, the number of
lists, and wild intervals. `lemB` (Leaves, Lists, OneScale): one scale for all curves at once.
`lemC` (OneStep, Chain): local times on two scales are close. `lemD` (MeanContact, MeanContactScale,
MeanContactD): the mean cost at a constant level. `lemE` (Contacts, Escape, Constant): constant
levels in place of curves. `lemV` (VisitMean): the mean number of visited blocks. `lemF` (LocalX,
Reduce, AllCurves): the cost of thinning is a constant times the local time, for all curves at once.
`lemG_of` and `priceLaw_of` (Sure, Step, Limit, Main): the end of the proof. -/
