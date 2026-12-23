# Almost sure laws: state of the work (paused)

Proof: `oracle/notes/almost-sure-lean.md`, repaired after the referee report (R1 to R8, S1). Contract with all definitions and statements, it elaborates: scratchpad `ascount/Contract.lean` (outside the repo, copy it if the machine goes away). The definitions are also in `AlmostSure/Basic.lean`.

**Built without sorry** (`oracle/lean/AlmostSure/`, axioms not yet checked, files not committed when I paused):
* S1 `Sequence.lean`: `first_law`, `Sure.ae` (failure probability C/n² gives almost surely for all large n), `Sure.mono/and/ae_and/mostly`.
* S2 `Bins.lean`: `complete`, also with ties. `Costs.lean`: `binCost_eq`, `binCost_le` (4.2), `freeCost_le`, `cost_eq`. `Cut.lean`: `IsState.cut` (cut a state at a point), `cut` (Lemma 1). `FullUps.lean`: `full_ups`.
* S4, half: `Regular.lean`: `exists_regular`, `exists_state`, `exists_cheap`, `val_zero_le` (Lemma 4).

**Unfinished**
* S3 `Shift.lean`: does NOT build. One error, line 59: replace `h1.trans_lt hk` by `show 0 < N by omega`. Errors after that line are possible. Goal: `IsState.shift` (move the knots of a state to the left).
* S3 `Measurable.lean`: drafted, never compiled, not on disk. Goals: `val_measurable : Measurable[regionField (z J) (z (J+1))] (val f n t A K z J)` and `isCount_sum`, as in the contract.
* S4 `reg_prob` (Lemma 3, uniform over densities with f ≤ M): not started. S5 `paste`, `oracle_blocks` and S8 `concentrate`, `oracle_loss_ae` (Theorem 3 (a)): not started. S10 to S12: only stated.

**Next step**: fix `Shift.lean`, write `Measurable.lean`, then `reg_prob`, `paste`, `concentrate`, `oracle_loss_ae`.

**Plans**: `reg_prob`: E exp(s(N-μ)) ≤ exp(μs²) for |s| ≤ 1 and a grid of mesh 1/n. `paste`: cut each state twice with `IsState.cut`, at z+v and z'-v; if the free cell left there is shorter than v, use its inner end as the cut point; fill the gaps with one bin. `concentrate`: clip at R_J, `independent_regions`, Hoeffding, `iid_transfer`.

**Traps**: `regionField` clashes with the global instance on `Batch`; prove lemmas for a general Ω with a map to `Batch`, then use `letI`. `Near` is ambiguous, write `SharpCount.Near`. (A3) does not follow from (A1), (A2). A cell may be free only at an inner block end. Use `Dens (ext f) _`, not f, inside blocks.

**Others**: another agent has S6 and S9 (`Moment*`, `Few*`). Agent a320b7e0cf2c88e7a has S7 (`Local*`) and uses `reg_prob`, `val_zero_le` and `exists_regular` from here.
