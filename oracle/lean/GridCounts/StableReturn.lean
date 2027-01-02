module
public import GridCounts.StableSplice
import Mathlib.Tactic

/-! # Splitting an edge at a nearby returning knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both new reduced costs are nonnegative. Their sum is bounded by
the old reduced cost plus a term depending on the height error and
the distances to the endpoints, independent of the total length.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b c s H : ℝ} {W : ℝ → ℝ}

/-- A vertex returning within H of a chord, with margin s in time. -/
def closeReturn (W : ℝ → ℝ) (H s a b c : ℝ) : Prop :=
  s ≤ b-a ∧ s ≤ c-b ∧ |W b - splitChord W b a c| ≤ H

theorem closeReturn.cost (h : closeReturn W H s a b c) (hs : 0 < s) :
    fee W id 0 a b + fee W id 0 b c - fee W id 0 a c ≤ 2*H^2/s := by
  obtain ⟨ha,hc,hh⟩ := h
  have h₁ := hs.trans_le ha
  have h₂ := hs.trans_le hc
  have hab := sub_pos.mp h₁
  have hbc := sub_pos.mp h₂
  have hi : 1/(b-a) + 1/(c-b) ≤ 2/s := by
    rw [show 2/s = 1/s+1/s by ring]
    exact add_le_add (one_div_le_one_div_of_le hs ha) (one_div_le_one_div_of_le hs hc)
  have he : (b-a)*(c-b)/(b-a+(c-b)) * |edgeTurn W a b c|^2 =
      (1/(b-a) + 1/(c-b)) * |W b - splitChord W b a c|^2 := by
    rw [edgeTurn_chord W hab hbc,sq_abs,sq_abs]
    have h₃ := sub_pos.mpr (hab.trans hbc)
    rw [show b-a+(c-b) = c-a by ring]
    field_simp
    ring
  have hm := mul_le_mul hi (pow_le_pow_left₀ (abs_nonneg _) hh 2)
    (sq_nonneg _) (by positivity)
  rw [← he,show 2/s*H^2 = 2*H^2/s by ring] at hm
  have hf := fee_splitGain W hab hbc
  unfold splitGain at hf
  linarith only [hf,hm,show 0 ≤ (b-a+(c-b))*(b-a)*(c-b)/4 by positivity]

theorem closeReturn.excess (h : closeReturn W H s a b c) (hs : 0 < s)
    (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (hc : c ∈ S ∩ Icc l r) :
    let e := edgeExcess S l (fee W id 0)
    e a b ≤ e a c + 2*H^2/s ∧ e b c ≤ e a c + 2*H^2/s := by
  have h₁ := edgeExcess_nonneg hf hl ha hb (sub_pos.mp (hs.trans_le h.1)) (fee W id 0)
  have h₂ := edgeExcess_nonneg hf hl hb hc (sub_pos.mp (hs.trans_le h.2.1)) (fee W id 0)
  dsimp only [edgeExcess] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h.cost hs]

end OracleCount.GridCone
