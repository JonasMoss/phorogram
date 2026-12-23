# State and next steps

1. Plan, statements, table: `oracle/notes/clt-lean.md`. The target `count_normal` is proved (Normal), with `count_normal_cdf` and `variance_upper`. No sorry, standard axioms (`CountCltCheck.lean`).
2. All lemmas of the table are done. 3d was not needed (note, section 4.2).
3. `shape_prob` (ShapeProb) is Lemma 3 for any law with `Steady` (density between two positive numbers). `Bounds.steady` gives this for `densLaw f`. `shapeEvent` and `shapeMark` are the G and τ of `Cutter`. Local units are length n^(-1/3) and height n^(1/3)/Λ, the same in every block.
4. `block_cut : Sloped f → Continuous f → HasCutter f` (BlockCut) is Lemma 4. For a general `Sloped f` pass first to the continuous g of `Sloped.exists_cont`: same law, same counts.
5. Open: only the later part `count_clt`, the limit of Var m/n (note, section 10, contract in section 12).
6. `Closure` is a short copy of `BorelCounts.Closure`: both that file and `H1Counts.Local` declare `OracleCount.Near`. Rename one, then delete the copy.
7. `lawTime μ` is Mathlib's `ProbabilityTheory.cdf μ`. The name `cdf` is taken by the line density. `before` and `upto` are taken by Ballot.
8. `wave_few` and `exists_windows` (Wave) are the inputs of 13c. `Moments.add`, `.tree`, `.const` handle moments.
9. `normal_limit` and `var_order` (NormalLimit) are for any statistic and any sequence of laws. They can be used for other counts.
10. For a larger class of densities prove `Regular`, `HasCutter` and `VarianceLow`, and use `count_normal_of` (Normal).
