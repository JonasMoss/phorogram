import Greedy.Starts
import Greedy.Pooling

/-!
See oracle/notes/greedy-starts.md for how to run these checks.
The unit of cost is the cube of the common integer length unit.
-/

namespace GreedyStarts

/-- Two initial bin counts with different odd parts give different nominal
grids at scale B. For the finer grid, at least a quarter of its cubed-width
sum is saved by adding the coarser grid's boundaries. The order condition
just puts the coarser result first. -/
theorem quarter_from_starts {B j k : Nat}
    (hj : 0 < j ∧ j ≤ B) (hk : 0 < k ∧ k ≤ B)
    (hdiff : oddPart j ≠ oddPart k) (horder : bandCount B j ≤ bandCount B k) :
    let m := bandCount B j
    let n := bandCount B k
    let d := m.gcd n
    let a := m / d
    let c := n / d
    d * (c * a^3) ≤ 4 * (d * GreedyPooling.saving a c) ∧
    (d * (c * a^3) = 4 * (d * GreedyPooling.saving a c) ↔ 2*n = 3*m) := by
  have hne := mt (bandCount_eq_iff hj hk).mp hdiff
  have hlt := Nat.lt_of_le_of_ne horder hne
  have hb := Nat.lt_of_le_of_lt (bandCount_spec hk.1 hk.2).1 (bandCount_spec hj.1 hj.2).2
  exact GreedyPooling.quarter_of_counts hlt hb

#print axioms oddPart_odd
#print axioms common_generation_iff
#print axioms menu_count
#print axioms GreedyPooling.cell_index_strict
#print axioms GreedyPooling.cell_index_lt
#print axioms GreedyPooling.split_identity
#print axioms GreedyPooling.saving_exact
#print axioms quarter_from_starts

end GreedyStarts
