# State and next steps

1. Plan, statements, table: `oracle/notes/clt-lean.md`. The target `count_normal` is proved (Normal), with `count_normal_cdf` and `variance_upper`. No sorry, standard axioms (`CountCltCheck.lean`).
2. All lemmas of the table are done. 3d was not needed (note, section 4.2).
3. `shape_prob` (ShapeProb) is Lemma 3 for any law with `Steady` (density between two positive numbers). `Bounds.steady` gives this for `densLaw f`. `shapeEvent` and `shapeMark` are the G and τ of `Cutter`. Local units are length n^(-1/3) and height n^(1/3)/Λ, the same in every block.
4. `block_cut : Sloped f → Continuous f → HasCutter f` (BlockCut) is Lemma 4. For a general `Sloped f` pass first to the continuous g of `Sloped.exists_cont`: same law, same counts.
5. The later part `count_clt`, the limit of Var m/n (plan: `oracle/notes/variance-limit-lean.md`), is proved from one hypothesis, `WindowNear` (LimitWindow), as `count_clt_near` (LimitVar). Open is only `window_near`. After it, `count_clt := count_clt_near fun _ _ h1 h2 => window_near h1 h2`.
   `grid_var` has the hypothesis `0 < C`, which the plan did not have. Without it the condition T/C ≤ k can be empty.
6. `Closure` is a short copy of `BorelCounts.Closure`: both that file and `H1Counts.Local` declare `OracleCount.Near`. Rename one, then delete the copy.
7. `lawTime μ` is Mathlib's `ProbabilityTheory.cdf μ`. The name `cdf` is taken by the line density. `before` and `upto` are taken by Ballot.
8. `wave_few` and `exists_windows` (Wave) are the inputs of 13c. `Moments.add`, `.tree`, `.const` handle moments.
9. `normal_limit` and `var_order` (NormalLimit) are for any statistic and any sequence of laws. They can be used for other counts.
10. For a larger class of densities prove `Regular`, `HasCutter` and `VarianceLow`, and use `count_normal_of` (Normal).
11. `count_clt_pieces_near` (LimitPieces) is the limit of Var m/n for finitely many smooth pieces, from `WindowNear`. The number v is the one of `count_clt_near`, since a sloped C¹ density is the case of one piece (`PieceSmooth.of_sloped`).
12. `Zoomed` (LimitZoom) is the change of units n f(x) = n' s φ(t + s x). It is stated for two sample sizes, so it serves also section 4.1 of `oracle/notes/clt-class-lean.md` (s = k, n' = n/k). `Zoomed.law` takes statistics with values in any space, so a row of windows goes over at once.
