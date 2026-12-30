module
public import GridCounts.StableVisitExteriorMenu
public import GridCounts.StableVisitExteriorWeight
import Mathlib.Tactic

/-! # A uniform contact cap for exponentially many exterior predictions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Trade the size of the eligible list for a larger fixed threshold per
bin. The threshold precedes the mesh and the choice of menu.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local



/-- The exceptional set can depend on the choice of prediction rule,
but the contact threshold cannot. -/
theorem stable_visit_exterior {K ε q C A B : ℝ} (hK : 0 < K) (hε : 0 < ε) (hq : 0 < q)
    (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 < B) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      ∀ Q : VisitExteriorTest,
      (∀ j (x y : ℕ → ℝ), (∀ i ≤ j, x i = y i) → ∀ P ⊆ range (j-1),
        ∀ p, Q j x P p → Q j y P p) →
      (∀ j (x : ℕ → ℝ), x 0 = 0 → (∀ i < j, x i < x (i+1)) →
        ∀ P ⊆ range (j-1), ε*t ≤ (P.card:ℝ) →
          ∃ (ι : Type) (_inst : Fintype ι) (E : ι → Set (ℝ → ℝ))
            (f : ι → ℕ → (ℝ → ℝ) → ℝ → ℝ),
          VisitExteriorMenu x P (exp (C*t)) E f ∧
          ∀ p, Q j x P p → (∀ i ∈ P, x (i+2)-x (i+1) ≤ B/t^2) ∧
            ∃ l, visitOrigin p ∈ E l ∧ visitOrigin p ∈ visitExteriorMany hu x (A/t^4) n (f l) P) →
      lineLaw.real (visitExteriorEvent k u t K ε Q) ≤ q := by
  let a := markCut K ε
  have ha : 0 < a := exp_pos _
  let b := a / exp (C/ε)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (8*A*√B/b)
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  refine ⟨n,hn',?_⟩
  filter_upwards [visit_exterior_rare hK hε hq] with u hrare hu k hk t Q hcon hQ
  have ht : 0 < t := by unfold t; positivity
  refine hrare k hk Q hcon ?_
  intro j x hx₀ hx P hp hcard
  obtain ⟨ι,inst,E,f,hm,h⟩ := hQ j x hx₀ hx P hp hcard
  have hj : 0 < j := by
    have hp' : 0 < P.card := Nat.cast_pos.mp ((mul_pos hε ht).trans_le hcard)
    have := card_le_card hp
    rw [card_range] at this
    omega
  have hd (i) (hi : i < j-1) : 0 ≤ markBound t a ∅ x i :=
    (markBound_pos ht ha (hx i (by omega)) (hx (i+1) (by omega))).le
  by_cases hex : ∃ p, Q j x P p
  · obtain ⟨p,hp'⟩ := hex
    have hh := hm.bound ht hu (jump_units hu (show t = _ from rfl)).1 hA hB hb
      (exp_pos _).le hn' ((div_lt_iff₀ hb).mp hn).le hx hx₀ hj hp (h _ hp').1 hd
    have hs : b^P.card * exp (C*t) ≤ a^P.card := by
      unfold b
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← exp_natCast_mul]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      rw [← mul_div_assoc,le_div_iff₀ hε]
      linarith only [mul_le_mul_of_nonneg_left hcard hC]
    refine le_trans (measureReal_mono ?_) (hh.trans (mul_le_mul_of_nonneg_left hs ?_))
    · exact fun p hp => ⟨(h p hp.1).2,hp.2⟩
    exact prod_nonneg fun i hi => mul_nonneg (mul_nonneg (by norm_num) (hd i (mem_range.mp hi)))
      (sqrt_nonneg _)
  have hno (p) : ¬Q j x P p := fun h => hex ⟨p,h⟩
  simp only [hno,false_and,Set.ofPred_false,measureReal_empty]
  exact mul_nonneg (prod_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (by norm_num) (hd i (mem_range.mp hi))) (sqrt_nonneg _))
    (pow_nonneg ha.le _)

end OracleCount.GridCone
