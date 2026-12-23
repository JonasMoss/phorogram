# Almost sure laws: state of the work

Proof: `oracle/notes/almost-sure-lean.md`. Contract with all definitions and statements: `almost-sure-contract.txt` in this folder. The definitions are in `AlmostSure/Basic.lean`.

**Built without sorry** (`oracle/lean/AlmostSure/`, headline theorems checked with `#print axioms`: only propext, Classical.choice, Quot.sound):
* S1 `Sequence.lean`: `first_law`, `Sure.ae`.
* S2 `Bins.lean`, `Costs.lean`, `Cut.lean` (Lemma 1), `FullUps.lean`.
* S3 `Shift.lean`, `Measurable.lean`: `val_measurable` (Lemma 2), `isCount_sum`.
* S4 `Regular.lean`: `val_zero_le` (Lemma 4). `RegProb.lean`: `reg_prob` (Lemma 3), failure probability C/n³, uniform over densities with f ≤ M, because Lemma 8 adds K of them.
* S5 `Trim.lean` (cut a state at both ends of its block), `Paste.lean`: `paste` (Lemma 5). `Scale.lean`: size of K. `OracleBlocks.lean`: `oracle_blocks` (Corollary 6).
* S8 `Hoeffding.lean`, `GoodBlocks.lean` (6.2), `Concentrate.lean`: `concentrate` (Lemma 9). `OracleLoss.lean`: `oracle_loss_ae` (**Theorem 3 (a)**).
* S10 `FullCompletion.lean` (completion for samples without ties, `card_le_ups`), `Compare.lean` (counts of states against the count of the pasted partition), `BlockGain.lean`, `GainSample.lean` (Lemma 11 for one sample), `Upgrade.lean`: `block_gain` (Lemma 11), `upgrade` (**Theorem U**).
* By the other agents: S6 `Moment*`, S7 `Local*` (`price_tail`), S9 `Few*`.

**Next**: S11 and S12 (`Final*`), with the S7 author. Nothing is open in S1 to S10.

**Traps**: `regionField` clashes with the global instance on `Batch`; prove lemmas for a general Ω with a map to `Batch`, then use `let`. `Near` is ambiguous, write `SharpCount.Near`. (A3) does not follow from (A1), (A2). A cell may be free only at an inner block end. Use `Dens (ext f) _`, not f, inside blocks. `Sure.and` and `Sure.ae` need the full name, since `Sure` unfolds to an existential.
