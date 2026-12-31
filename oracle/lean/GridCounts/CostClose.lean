module
public import GridCounts.CostCenter
import Mathlib.Tactic

/-! # Removing the chord of the coupling error

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
A vertical shift of either cumulative path has no effect. The
interpolated endpoint error is bounded by the same uniform tolerance.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {A B ρ ω : ℝ}

def MassClose (A B ρ : ℝ) (M N : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ t ∈ Icc A B, |N t - M t - c| ≤ ρ

theorem MassClose.symm (h : MassClose A B ρ M N) : MassClose A B ρ N M := by
  obtain ⟨c,hc⟩ := h
  refine ⟨-c,fun t ht => ?_⟩
  rw [show M t - N t - -c = -(N t - M t - c) by ring,abs_neg]
  exact hc t ht

theorem cost_center_right (M : ℝ → ℝ) (A B : ℝ) : costCenter M A B B = 0 := by
  by_cases h : B = A
  · simp [h,costCenter]
  simp [costCenter,chordSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem MassClose.center (h : MassClose A B ρ M N) {t : ℝ} (ht : t ∈ Icc A B) :
    |costCenter N A B t - costCenter M A B t| ≤ 2*ρ := by
  have hab := ht.1.trans ht.2
  obtain ⟨c,hc⟩ := h
  rcases hab.eq_or_lt with h|h
  · have he : t = A := (ht.2.trans_eq h.symm).antisymm ht.1
    have := (abs_nonneg _).trans (hc t ht)
    simp [costCenter,he,show 0 ≤ 2*ρ by positivity]
  let u := (t-A)/(B-A)
  have hw := sub_pos.mpr h
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hw.le
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one hw).mpr (sub_le_sub_right ht.2 _))
  let e := fun z => N z - M z - c
  have ha : |e A| ≤ ρ := hc _ (left_mem_Icc.mpr hab)
  have hb : |e B| ≤ ρ := hc _ (right_mem_Icc.mpr hab)
  have hchord : |(1-u)*e A + u*e B| ≤ ρ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg hu]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hv)
      (mul_le_mul_of_nonneg_left hb hu)).trans_eq (by ring)
  rw [show costCenter N A B t - costCenter M A B t =
      e t - ((1-u)*e A + u*e B) by unfold costCenter chordSlope u e; ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hc t ht) hchord)

theorem BoundedSlope.reverse_sub (h : BoundedSlope A B ω (g-q)) :
    BoundedSlope A B ω (q-g) := by
  rw [← neg_sub]
  refine ⟨h.nonneg,h.cont.neg,h.diff.neg,fun t ht => ?_⟩
  rw [deriv.neg,abs_neg]
  exact h.bound t ht

end OracleCount.GridCone
