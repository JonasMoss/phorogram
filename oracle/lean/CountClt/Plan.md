# State and next steps

1. Plan, statements, table: `oracle/notes/clt-lean.md`. Target `count_normal`. The contract in section 12 elaborates, with `sorry` as the only warning.
2. Done, no sorry, standard axioms (`CountCltCheck.lean`): 0a (Closure, Interval, Splits), 0b (IntervalMeas), 3b (Sorted), 6a (Charge, PoissonWindow), and the first tools.
3. `Closure` is a short copy of `BorelCounts.Closure`: both that file and `H1Counts.Local` declare `OracleCount.Near`. Rename one, then delete the copy.
4. `lawTime μ` is Mathlib's `ProbabilityTheory.cdf μ`. The name `cdf` is taken by the line density.
5. Next on the critical path: 3c `points_law`, 3d `zone_follow`, then 3e, 3f, 4b.
6. Can run beside it, no open needs: 0c, 4a, 5a, 6b, 13a, 13b, 14a. After them: 5b (after 5a), 14b (after 14a).
7. For 6b and 13b: build one `UpSet` for the whole partition, then use `UpSet.mono` for each block or piece. `Moments.add`, `.tree`, `.const` handle the moments.
