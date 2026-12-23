# S7 (Lemmas 7 and 8 of almost-sure-lean.md), done

`price_tail` is proved in the form of the contract, section S7. All files are in `lean/AlmostSure/`, build with lake, and have no sorry. `#print axioms` on `price_tail`, `IsState.extend`, `local_tail` and `block_prob` gives propext, Classical.choice and Quot.sound only.

| File | Content |
|---|---|
| `LocalExtend.lean` | `IsState.extend`: a state extends to a partition of [0,1] that keeps its bins |
| `LocalDensity.lean` | `exists_local`: the density F that equals f on the block, moved to 1/2, and is positive next to it |
| `LocalLaw.lean` | `region_law`: an event of the block has the same probability under f and F. States move with their costs |
| `LocalLoss.lean` | `state_loss`: loss of the extended partition near the block. `occ_le_ups`: occupied bins have up-crossings |
| `LocalTail.lean` | `local_tail`: Lemma 7 for F |
| `LocalPrice.lean` | `block_price`, `block_prob`: Lemma 8 for one block. `price_tail`: all blocks |

Differences from the note:
* `reg_prob` has failure probability C/n³, because each block has its own density and there are n^{1/15} blocks.
* Lemma 7 is an event for all states at once. U_J is not defined, and nothing is said on its measurability.
* The event moved from f to F is |Y_J| ≤ ηU/T + W⁰_J, which is measurable in the block. The bound on W⁰_J is used under f only.
* The bound is |Y_J| ≤ ηU/T + W⁰_J, without the factors 2.
* The tail bound is used with r = 300. The states need not be full for the bound of the count by up-crossings.
