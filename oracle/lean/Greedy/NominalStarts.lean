import Greedy.Starts
import Greedy.NominalCoarse

/-!
# Nominal midpoint coverage starting from any menu

This composes the odd-part count with the finite coverage theorem. Inputs
are the original menu js and the scale bound B. The sites are x/G for
0 ≤ x < G, and no divisibility of G by any of the counts is required.
-/
namespace GreedyNominal

open GreedyStarts

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons]
    apply List.nodup_cons.mpr
    constructor
    · simp
    · exact distinct _
termination_by xs.length
decreasing_by
  subst_vars
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The comparison sites counted here are far from **all** nominal
cell midpoints of all the starts. Repeating counts, or repeating odd
parts by doubling, does not increase the coverage guarantee. -/
theorem coverage_starts {D G B Q H : Nat} {js : List Nat}
    (hg : 0 < G) (hd : 2 ≤ D) (hh : 0 < H) (hs : D*B ≤ H*G)
    (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B)
    (hp : 0 < Q) (hq : Q^3 ≤ (js.map oddPart).eraseDups.length) :
    Q * (farSites D G (js.map (bandCount B))).length ≤ 3 * D * H * G := by
  let ms := js.map (bandCount B)
  have hband : ∀ m ∈ ms.eraseDups, m ≤ B ∧ B < 2*m := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
    exact bandCount_spec (hjs j hj).1 (hjs j hj).2
  have hn : Q^3 ≤ ms.eraseDups.length := by
    unfold ms
    rw [menu_count js hjs]
    exact hq
  have he : farSites D G ms = farSites D G ms.eraseDups := by
    unfold farSites
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp
  change Q * (farSites D G ms).length ≤ _
  rw [he]
  exact coverage_coarse hg hd hh hs hband (distinct ms) hp hn

#print axioms GreedyNominal.coverage_starts

end GreedyNominal
