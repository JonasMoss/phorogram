module
public import GridCounts.StableTollRunHeight
public import GridCounts.StableVisitCutFee
public import GridCounts.StableVisitCutGap
import Mathlib.Tactic

/-! # No crossing on an expensive stretch

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At any meeting the insertion tests bound the exchange cost by zero.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

section Crossing

variable {a b c d p L R : ℝ} {W : ℝ → ℝ}

private theorem chord_gap_sign (hl : L ≤ p) (hr : p ≤ R)
    (he : splitChord W p a b = splitChord W p c d) :
    (splitChord W L a b - splitChord W L c d) *
      (splitChord W R a b - splitChord W R c d) ≤ 0 := by
  let s := edgeSlope W a b - edgeSlope W c d
  have h (z : ℝ) : splitChord W z a b - splitChord W z c d = (z-p)*s := by
    unfold s edgeSlope
    unfold splitChord at he ⊢
    linear_combination he
  rw [h L,h R,show (L-p)*s*((R-p)*s) = (L-p)*((R-p)*s^2) by ring]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
    (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

/-- Equality at a point in a positive-length overlap implies a meeting. -/
theorem visitMeet.of_chord_eq (hab : a < b) (hcd : c < d) (had : a < d) (hcb : c < b)
    (ha : a ≤ p) (hb : p ≤ b) (hc : c ≤ p) (hd : p ≤ d)
    (he : splitChord W p a b = splitChord W p c d) : visitMeet W a b c d := by
  have h₁ : splitChord W a a b = W a := by simp [splitChord]
  have h₂ : splitChord W b a b = W b := by simp [splitChord,(sub_pos.mpr hab).ne']
  have h₃ : splitChord W c c d = W c := by simp [splitChord]
  have h₄ : splitChord W d c d = W d := by simp [splitChord,(sub_pos.mpr hcd).ne']
  rcases lt_trichotomy a c with h|h|h
  · rcases lt_trichotomy b d with h'|h'|h'
    · have hs := chord_gap_sign hc hb he
      rw [h₃,h₂] at hs
      exact .inr (.inr (.inl ⟨h,hcb,h',by linarith only [hs]⟩))
    · exact .inr (.inl h')
    · have hs := chord_gap_sign hc hd he
      rw [h₃,h₄] at hs
      exact .inr (.inr (.inr (.inr (.inl ⟨h,hcd,h',by linarith only [hs]⟩))))
  · exact .inl h
  · rcases lt_trichotomy b d with h'|h'|h'
    · have hs := chord_gap_sign ha hb he
      rw [h₁,h₂] at hs
      exact .inr (.inr (.inr (.inr (.inr ⟨h,hab,h',hs⟩))))
    · exact .inr (.inl h')
    · have hs := chord_gap_sign ha hd he
      rw [h₁,h₄] at hs
      exact .inr (.inr (.inr (.inl ⟨h,had,h',by linarith only [hs]⟩)))

/-- A meeting costs nothing when neither edge admits a profitable unpriced
split at the opposite endpoints. Both crossed and original fees include
the same two prices. -/
theorem visitMeet.fee_nonpos (h : visitMeet W a b c d) (v : ℝ)
    (hx : ∀ z, z = c ∨ z = d → a < z → z < b →
      splitGain (z-a) (b-z) |edgeTurn W a z b| ≤ 0)
    (hy : ∀ z, z = a ∨ z = b → c < z → z < d →
      splitGain (z-c) (d-z) |edgeTurn W c z d| ≤ 0) :
    visitCrossFee (fee W id v) a b c d ≤ 0 := by
  rw [show visitCrossFee (fee W id v) a b c d = visitCrossFee (fee W id 0) a b c d by
    unfold visitCrossFee fee; ring]
  rcases h with h|h|⟨h₁,h₂,h₃,hs⟩|⟨h₁,h₂,h₃,hs⟩|⟨h₁,h₂,h₃,hs⟩|⟨h₁,h₂,h₃,hs⟩
  · simp only [visitCrossFee,h,add_comm,sub_self,le_refl]
  · simp only [visitCrossFee,h,sub_self,le_refl]
  · have h' : visitInterleave W 0 0 a c b d := ⟨h₁,h₂,h₃,by simp,hs⟩
    simpa only [zero_div] using h'.fee_bound
      ((hx c (.inl rfl) h₁ h₂).trans (le_max_right _ _))
      ((hy b (.inr rfl) h₂ h₃).trans (le_max_right _ _))
  · rw [visit_fee_symm]
    have h' : visitInterleave W 0 0 c a d b := ⟨h₁,h₂,h₃,by simp,hs⟩
    simpa only [zero_div] using h'.fee_bound
      ((hy a (.inl rfl) h₁ h₂).trans (le_max_right _ _))
      ((hx d (.inr rfl) h₂ h₃).trans (le_max_right _ _))
  · exact visit_nested_fee 0 h₁ h₂ h₃ hs
  rw [visit_fee_symm]
  exact visit_nested_fee 0 h₁ h₂ h₃ hs

end Crossing

end OracleCount.GridCone
