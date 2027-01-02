module
public import GridCounts.StableVisitPartnerRate
import Mathlib.Tactic

/-! # Counting colorings that separate anchors from marked sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The zero color keeps an anchor outside the exchange. Marked sites must
receive nonzero colors. The count factors over the coordinates.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitColorSites {k n : ℕ} (f : Fin k → Fin (n+1)) : Set (Fin k) :=
  {i | f i ≠ 0}

theorem visit_color_count {k n : ℕ} (A B : Finset (Fin k)) (hd : Disjoint A B) :
    (((univ : Finset (Fin k → Fin (n+1))).filter (fun f =>
      (∀ i ∈ A, i ∉ visitColorSites f) ∧ (∀ i ∈ B, i ∈ visitColorSites f))).card : ℝ) =
      Fintype.card (Fin k → Fin (n+1)) *
        ((1/((n:ℝ)+1))^A.card * ((n:ℝ)/((n:ℝ)+1))^B.card) := by
  let s (i : Fin k) : Finset (Fin (n+1)) :=
    if i ∈ A then {0} else if i ∈ B then univ.erase 0 else univ
  have he : (univ : Finset (Fin k → Fin (n+1))).filter (fun f =>
      (∀ i ∈ A, i ∉ visitColorSites f) ∧ (∀ i ∈ B, i ∈ visitColorSites f)) =
      Fintype.piFinset s := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,visitColorSites,
      Set.mem_ofPred_eq,not_not]
    constructor
    · rintro ⟨hA,hB⟩ i
      by_cases ha : i ∈ A
      · simp [s,ha,hA i ha]
      by_cases hb : i ∈ B
      · simp [s,ha,hb,hB i hb]
      simp [s,ha,hb]
    intro h
    constructor
    · intro i hi
      simpa [s,hi] using h i
    intro i hi
    have ha := disjoint_right.mp hd hi
    simpa [s,ha,hi] using h i
  have hs (i : Fin k) : ((s i).card:ℝ) = ((n:ℝ)+1) *
      ((if i ∈ A then 1/((n:ℝ)+1) else 1) * (if i ∈ B then (n:ℝ)/((n:ℝ)+1) else 1)) := by
    by_cases ha : i ∈ A
    · simp [s,ha,disjoint_left.mp hd ha]
      field_simp
    by_cases hb : i ∈ B
    · simp [s,ha,hb,card_erase_of_mem]
      field_simp
    simp [s,ha,hb]
  rw [he,Fintype.card_piFinset,Nat.cast_prod]
  simp_rw [hs]
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter]
  simp [div_pow]

end OracleCount.GridCone
