# State and next steps

1. Plan, statements, table: `oracle/notes/clt-lean.md`. Target `count_normal`. The contract in section 12 elaborates, with `sorry` as the only warning.
2. Done, no sorry, standard axioms (`CountCltCheck.lean`): 0a, 0b, 0c, 3b, 3c, 3e, 3f, 4a, 4b, 5a, 6a, 6b, 13a, 13b, 14a, 14b, and the first tools. 3d is not needed (note, section 4.2).
3. `shape_prob` (ShapeProb) is Lemma 3 for any law with `Steady` (density between two positive numbers). `Bounds.steady` gives this for `densLaw f`. `shapeEvent` and `shapeMark` are the G and τ of `Cutter`. Local units are length n^(-1/3) and height n^(1/3)/Λ, the same in every block.
4. `block_cut : Sloped f → Continuous f → HasCutter f` (BlockCut) is Lemma 4. For a general `Sloped f` pass first to the continuous g of `Sloped.exists_cont`: same law, same counts.
5. Open: 5b, then 8' and M2, then 13c, then 15.
6. `Closure` is a short copy of `BorelCounts.Closure`: both that file and `H1Counts.Local` declare `OracleCount.Near`. Rename one, then delete the copy.
7. `lawTime μ` is Mathlib's `ProbabilityTheory.cdf μ`. The name `cdf` is taken by the line density. `before` and `upto` are taken by Ballot.
8. `wave_few` and `exists_windows` (Wave) are the inputs of 13c. `Moments.add`, `.tree`, `.const` handle moments.
