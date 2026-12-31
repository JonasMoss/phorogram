module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Energy loss and target contrast in one merge

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i), the energy
estimate. Replace two consecutive bins by one. The excess of the
centred chord energy over twice the excess histogram loss is bounded
by the difference of cubic lengths times a derivative bound. These
cubic differences telescope on any run of bins.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a b c A B D E : ℝ} {M Y f q : ℝ → ℝ} {S : Set ℝ}

private theorem chord_energy_merge (Y : ℝ → ℝ) (hab : a < b) (hbc : b < c) :
    (Y b-Y a)^2/(b-a) + (Y c-Y b)^2/(c-b) - (Y c-Y a)^2/(c-a) =
      (b-a)*(c-b)/(c-a)*(chordSlope Y a b-chordSlope Y b c)^2 := by
  have hl := sub_pos.mpr hab
  have hr := sub_pos.mpr hbc
  have hu := sub_pos.mpr (hab.trans hbc)
  unfold chordSlope
  field_simp
  ring

private theorem merge_bound {l r X P Q : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hf : |P| ≤ E*(l+r)) (hq : |Q| ≤ D*(l+r)) :
    l*r/(l+r)*(X-P)^2 + 2*(l*r/(l+r)*(Q^2-(X-Q)^2)) ≤
      (2*D^2+2*E^2)*((l+r)^3-l^3-r^3) := by
  have h₁ : P^2 ≤ (E*(l+r))^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hf 2
  have h₂ : Q^2 ≤ (D*(l+r))^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hq 2
  have he : (X-P)^2 + 2*(Q^2-(X-Q)^2) ≤ (6*D^2+6*E^2)*(l+r)^2 := by
    linarith only [h₁,h₂,sq_nonneg (X+P-2*Q),sq_nonneg (P+Q),sq_nonneg P]
  rw [mul_left_comm 2,← mul_add]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ l*r/(l+r))).trans_eq ?_
  field_simp
  ring

/-- Bound the extra energy in two bins without assuming optimality.
The fee difference is taken at zero price. -/
theorem visit_energy_merge
    (h : CentredOn (S ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q)
    (ha : a ∈ S ∩ Icc A B) (hb : b ∈ S ∩ Icc A B) (hc : c ∈ S ∩ Icc A B)
    (hab : a < b) (hbc : b < c) :
    (Y b-Y a)^2/(b-a) + (Y c-Y b)^2/(c-b) - (Y c-Y a)^2/(c-a) +
      2*(histogramFee M q 0 a c - (histogramFee M q 0 a b + histogramFee M q 0 b c)) ≤
      (2*D^2+2*E^2)*((c-a)^3-(b-a)^3-(c-b)^3) := by
  have he {u v : ℝ} (hu : u ∈ S ∩ Icc A B) (hv : v ∈ S ∩ Icc A B) (huv : u < v) :
      chordSlope Y u v = chordSlope M u v-binMean f u v := by
    rw [chordSlope,h _ hu _ hv huv,sub_div,chordSlope,binMean]
  rw [chord_energy_merge Y hab hbc,he ha hb hab,he hb hc hbc,sub_sub_sub_comm,
    histogramFee_merge M 0 hab hbc (hq.cont.mono (Icc_subset_Icc ha.2.1 hc.2.2)),
    sub_zero,show c-a = b-a+(c-b) by ring]
  apply merge_bound (sub_pos.mpr hab) (sub_pos.mpr hbc)
  · rw [show b-a+(c-b) = c-a by ring]
    exact hf.mean_contrast ha.2.1 hab hbc hc.2.2
  · rw [show b-a+(c-b) = c-a by ring]
    exact hq.mean_contrast ha.2.1 hab hbc hc.2.2

end OracleCount.GridCone
