# State and next steps

1. The cheaper route (section 7 of the referee report) holds. I checked all four points. No limit in L and no subsequences are needed (section 8 of the note).
2. `oracle/notes/clt-lean.md` is revised: target `count_normal`, wider class, R1 to R9, new table, new contract. Not proofread after assembly.
3. The contract elaborated, except for one later change: `hm` in `window_clt` now allows comparable masses.
4. Compile, no sorry: Closure (251), Interval (520), Splits (244), IntervalMeas (172). This is 0a and 0b. Axioms not printed yet.
5. WIP: Sorted (108), `field_of_counts` (Lemma 3b). Last edits not checked.
6. The root `CountClt.lean` and `CountCltCheck.lean` do not import the new files yet. Add Splits and IntervalMeas.
7. After that the contract must drop its own `winCost` to `Splits.add`, since these names are then declared twice.
8. `Closure` is a short copy of `BorelCounts.Closure`: both that file and `H1Counts.Local` declare `OracleCount.Near`. Rename one, then delete the copy.
9. Next: 6a `poisson_window` (not started). Start from `local_envelope_moments`, `Starts.charge`, `tree_bound`.
10. It must hold for every curve v, any law, Poisson size. All moments of V by Minkowski over the depths (`treeSum_moments` has two only).
11. Then in parallel: 3c, 3d, 4a, 5a, 13a, 14a (table in section 9 of the note).
