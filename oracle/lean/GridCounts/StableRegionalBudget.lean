module
public import GridCounts.StableRegionalTree
import Mathlib.Tactic

/-! # Summing the tail over occupied cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Remove two generations per step, then sum the remaining occupation
bounds with geometric weights. The threshold can precede the depth.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

def regionalBudget (L h : ℕ) (V : ℕ → ℝ) :=
  ∑ p ∈ Finset.Ico L (h+1), regionalRatio^p * ∑ j ∈ range (h+1-2*p), V j

theorem regional_sum {A : Finset ℕ} {h L : ℕ} {V U : ℕ → ℝ} {T : ℝ}
    (hL : 1 ≤ L) (hT : 0 < T)
    (hf : ∀ j ≤ h, ((A.image fun l => l/2^(h-j)).card:ℝ) ≤ V j)
    (hc : ∀ p : ℕ, ∀ S ⊆ A, (∀ l ∈ S, T*regionalRatio^p ≤ U l) →
      (p:ℝ)*(4*log regionalRatio)*S.card ≤ log 3 * (nodes h S:ℝ))
    (hu : ∀ l ∈ A, T*regionalRatio^L ≤ U l) :
    ∑ l ∈ A, U l ≤ (T*regionalRatio*(log 3/regionalLoss))*regionalBudget L h V := by
  let S (p : ℕ) := A.filter fun l => T*regionalRatio^p ≤ U l
  have hb (p : ℕ) (hp : 1 ≤ p) :
      ((S p).card:ℝ) ≤ log 3 / regionalLoss * (∑ j ∈ range (h+1-2*p), V j) := by
    apply regional_card hp _ (hc p (S p) (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
    intro j hj
    exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_mono _ (show S p ⊆ A from filter_subset ..)))).trans (hf j hj)
  have hz (p) (hp : h < p) : S p = ∅ := by
    have he := hb p (by omega)
    rw [show h+1-2*p = 0 by omega,Finset.range_zero,sum_empty,mul_zero] at he
    exact card_eq_zero.mp (Nat.cast_nonpos.mp he)
  have hs (l) (hl : l ∈ A) : U l ≤
      ∑ p ∈ Finset.Ico L (h+1), if l ∈ S p then T*regionalRatio*regionalRatio^p else 0 := by
    have h₁ (p) (hp : h < p) : l ∉ S p := by rw [hz p hp]; simp
    let I := (Finset.Ico L (h+1)).filter fun p => l ∈ S p
    have h₂ : l ∈ S L := mem_filter.mpr ⟨hl,hu _ hl⟩
    have h₃ : L ≤ h := le_of_not_gt fun hn => h₁ L hn h₂
    have hi : I.Nonempty := ⟨L,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,h₂⟩⟩
    let p := I.max' hi
    have hp := mem_Ico.mp (mem_filter.mp (show p ∈ I from max'_mem I hi)).1
    have hp' : U l ≤ T*regionalRatio*regionalRatio^p := by
      rw [mul_assoc,mul_comm regionalRatio,← pow_succ]
      by_contra! hn
      have hm : l ∈ S (p+1) := mem_filter.mpr ⟨hl,hn.le⟩
      by_cases he : h < p+1
      · exact h₁ _ he hm
      have he' : p+1 ∈ I := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hm⟩
      exact (Nat.lt_succ_self p).not_ge (le_max' I _ he')
    rw [← sum_filter]
    have := regionalRatio_pos
    exact hp'.trans (single_le_sum (f:=fun i => T*regionalRatio*regionalRatio^i)
      (fun _ _ => by positivity) (show p ∈ I from max'_mem I hi))
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm,regionalBudget,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have he : A.filter (fun l => l ∈ S p) = S p := by
    ext l
    exact (mem_filter.trans (and_iff_right_of_imp (fun h => (filter_subset ..) h)))
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]
  have := regionalRatio_pos
  exact (mul_le_mul_of_nonneg_right (hb p (hL.trans (mem_Ico.mp hp).1))
    (by positivity : 0 ≤ T*regionalRatio*regionalRatio^p)).trans_eq (by ring)

private theorem regional_geom (L h : ℕ) :
    ∑ p ∈ Finset.Ico L (h+1), (7/8:ℝ)^p ≤ 8*(7/8:ℝ)^L := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← mul_sum,mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
  linarith [show (0:ℝ) ≤ (7/8:ℝ)^(h+1-L) by positivity]

theorem regionalBudget.le {V : ℕ → ℝ} {B : ℝ} {h : ℕ} (hB : 0 ≤ B)
    (hv : ∀ j ≤ h, V j ≤ B*√((2:ℝ)^j)) (L : ℕ) :
    regionalBudget L h V ≤ 80*B*√((2:ℝ)^h)*(7/8:ℝ)^L := by
  have h₁ (p : ℕ) : (∑ j ∈ range (h+1-2*p), V j) ≤
      10*B*√((2:ℝ)^h)/2^p := by
    by_cases he : 2*p ≤ h
    · let m := h-2*p
      have h₂ : h+1-2*p = m+1 := by unfold m; omega
      rw [h₂]
      calc
        _ ≤ ∑ j ∈ range (m+1), B*((6/5:ℝ)^(m-j)*√((2:ℝ)^j)) := by
          refine sum_le_sum fun j hj => ?_
          refine (hv j (by have := mem_range.mp hj; unfold m at *; omega)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) hB
        _ ≤ B*(10*√((2:ℝ)^m)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (geometric_past m) hB
        _ = _ := by
          have hm : h = m+2*p := by unfold m; omega
          rw [hm,pow_add,pow_mul,← pow_right_comm (2:ℝ) p 2,
            sqrt_mul (by positivity),sqrt_sq (by positivity)]
          field_simp
    rw [show h+1-2*p = 0 by omega,Finset.range_zero,sum_empty]
    positivity
  calc
    _ ≤ ∑ p ∈ Finset.Ico L (h+1), 10*B*√((2:ℝ)^h)*(7/8:ℝ)^p := by
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_left (h₁ p) (pow_nonneg regionalRatio_pos.le p)).trans_eq ?_
      rw [show (7/8:ℝ) = regionalRatio/2 by norm_num [regionalRatio],div_pow]
      ring
    _ ≤ 10*B*√((2:ℝ)^h)*(8*(7/8:ℝ)^L) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (regional_geom L h) (by positivity)
    _ = _ := by ring

end OracleCount.GridCone
