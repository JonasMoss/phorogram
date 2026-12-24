module

public import LineCount.Main
public import LineThreshold.Main
import Mathlib.Tactic

/-! # The half-line theorems for `HalfH1`

The count and the contents on [0,∞) for the densities `HalfH1`, the fits `HalfFit`, the loss
`halfLoss` and the law `halfLaw`. These are the objects of the sharp risk (`half_sharp_risk`) and of
the threshold for the number of bins (`half_threshold_iff`).

`half_law`: the count and the contents. `half_law_counts`: all counts attained arbitrarily close to
the least loss. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open HalfRisk
open LineThreshold (Likely MonoTails)
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {c ε τ : ℝ}

/-- The number of occupied bins is close to c n^{2/3}, and the shares of the bins with k
observations are close to the Borel masses. -/
def LawAt (c ε : ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) - c| ≤ ε ∧ 0 < occupied X B ∧
    Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
    ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε

theorem countLaw_iff : CountLaw f ε X B ↔ LawAt (SharpCount.countC * ∫ x, rate f x) ε X B := Iff.rfl

/-- The loss on [0,∞) is within τ of the least loss. -/
def HalfNear (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  HalfFit X B ∧ ∀ C, HalfFit X C → halfLoss f X B ≤ halfLoss f X C + τ

/-- The tail of a density on [0,∞) is monotone, and some positive moment is finite. -/
structure HalfTame (f : ℝ → ℝ) : Prop where
  right : ∃ R : ℝ, AntitoneOn f (Ici R)
  moment : ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun x => x^δ * f x) (Ici 0)

theorem HalfTame.monoTails (h : HalfTame f) : MonoTails (Ici 0) f := by
  obtain ⟨R, hR⟩ := h.right
  refine ⟨⟨R, hR.mono inter_subset_right⟩, 0, fun x hx y hy _ => ?_⟩
  rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]

theorem Tame.monoTails (h : Tame f) : MonoTails univ f := by
  obtain ⟨R, hR⟩ := h.right
  obtain ⟨R', hR'⟩ := h.left
  exact ⟨⟨R, hR.mono inter_subset_right⟩, R', hR'.mono inter_subset_right⟩

/-! ### The density continued by zero -/

theorem halfNear_iff : HalfNear f X τ B ↔ NearIn (Ici 0) (cut f) X τ B := by
  have h1 (C : Bins) : HalfFit X C ↔ FitIn (Ici 0) X C := Iff.rfl
  unfold HalfNear NearIn
  rw [← h1]
  refine and_congr_right fun hB => forall₂_congr fun C hC => ?_
  rw [halfLoss_eq f hB, halfLoss_eq f hC]

theorem cut_rate : (rate (cut f)) =ᵐ[volume] (Ici (0:ℝ)).indicator (rate f) := by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [indicator_of_notMem (notMem_Ici.mpr h), rate, cut_neg h, zero_mul,
      Real.zero_rpow (by norm_num)]
  · rw [indicator_of_mem (mem_Ici.mpr h.le), rate, rate, cut_eq h.le, LineThreshold.cut_deriv hx,
      HalfRisk.slope, indicator_of_mem (mem_Ioi.mpr h)]

theorem cut_h1On (h : HalfH1 f) : H1On (Ici 0) (cut f) := by
  refine ⟨.inr rfl, h.density, fun x hx => indicator_of_notMem hx f, fun a ha b hab => ?_, ?_⟩
  · have ha' : 0 ≤ a := ha
    refine ((h.ac b (ha'.trans hab)).mono ?_).congr fun x hx => ?_
    · rw [uIcc_of_le hab, uIcc_of_le (ha'.trans hab)]; exact Icc_subset_Icc_left ha'
    · rw [uIcc_of_le hab] at hx
      exact (cut_eq (ha'.trans hx.1)).symm
  · refine ((slope_sq h).congr ?_).integrableOn
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rw [LineThreshold.cut_deriv hx]

theorem cut_tame (h : HalfTame f) : Tame (cut f) := by
  obtain ⟨R, hR⟩ := h.right
  obtain ⟨δ, hδ, hm⟩ := h.moment
  refine ⟨⟨max 0 R, fun x hx y hy hxy => ?_⟩, ⟨-1, fun x hx y hy _ => ?_⟩, δ, hδ, ?_⟩
  · have hx' := max_le_iff.mp (mem_Ici.mp hx)
    have hy' := max_le_iff.mp (mem_Ici.mp hy)
    rw [cut_eq hx'.1, cut_eq hy'.1]
    exact hR hx'.2 hy'.2 hxy
  · have hx' := mem_Iic.mp hx
    have hy' := mem_Iic.mp hy
    rw [cut_neg (by linarith), cut_neg (by linarith)]
  · refine (hm.integrable_indicator measurableSet_Ici).congr (ae_of_all _ fun x => ?_)
    rcases le_or_gt 0 x with hx | hx
    · simp only [indicator_of_mem (mem_Ici.mpr hx), cut_eq hx, abs_of_nonneg hx]
    · simp only [indicator_of_notMem (notMem_Ici.mpr hx), cut_neg hx, mul_zero]

/-! ### The theorems -/

/-- **The sharp count and the Borel law on [0,∞).** -/
theorem half_law (h : HalfH1 f) (ht : HalfTame f) :
    IntegrableOn (rate f) (Ici 0) ∧ 0 < ∫ x in Ici 0, rate f x ∧
    ∀ ε : ℝ, 0 < ε → Likely (halfLaw f) fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, HalfNear f X τ B →
      LawAt (SharpCount.countC * ∫ x in Ici 0, rate f x) ε X B := by
  obtain ⟨h1, h2, h3⟩ := count_law_on (cut_h1On h) (cut_tame ht)
  have h4 : (∫ x, rate (cut f) x) = ∫ x in Ici 0, rate f x := by
    rw [integral_congr_ae cut_rate, integral_indicator measurableSet_Ici]
  rw [h4] at h2
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mp (h1.congr cut_rate), h2, fun ε hε => ?_⟩
  rw [halfLaw_eq]
  have h5 := h3 ε hε
  simp only [countLaw_iff, h4] at h5
  simp only [halfNear_iff]
  exact h5

/-- All counts on [0,∞) that are attained arbitrarily close to the least loss. -/
theorem half_law_counts (h : HalfH1 f) (ht : HalfTame f) (hε : 0 < ε) :
    Likely (halfLaw f) fun n X => ∀ m : ℕ, (∀ τ : ℝ, 0 < τ → ∃ B, HalfNear f X τ B ∧
      occupied X B = m) →
      |(m:ℝ)/(n:ℝ)^(2/3:ℝ) - SharpCount.countC * ∫ x in Ici 0, rate f x| ≤ ε := by
  refine ((half_law h ht).2.2 ε hε).mono (Eventually.of_forall fun n X ⟨τ, hτ, hX⟩ m hm => ?_)
  obtain ⟨B, hB, rfl⟩ := hm τ hτ
  exact (hX B hB).1

end OracleCount.LineCount
