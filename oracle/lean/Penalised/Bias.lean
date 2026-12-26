module
public import Penalised.Select
public import H1Counts.Public
import Mathlib.Tactic

/-! A sample-wise Sobolev bound. Only the count errors on bins of length between
w and 2w remain to be controlled. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {B : Bins} {w δ price : ℝ} {X : Fin n → ℝ} {f g : ℝ → ℝ}

theorem histLoss_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = histLoss (ext f) X B := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

theorem measurable_histLoss (hf : H1Density f) (n : ℕ) (B : Bins) (hb : FreePartition B) :
    Measurable fun X : Fin n → ℝ => histLoss f X B := by
  simp_rw [histLoss_ext f, hb.histLoss_cont _ hf.dens.cont]
  apply Finset.measurable_sum
  intro e he
  simp_rw [loss_centered hf.dens.cont (hb.proper e he).2.1 0]
  unfold massErr
  exact (measurable_const.add (((measurable_sampleMass n _ _).sub
    measurable_const).pow_const (2:ℕ) |>.div_const _)).sub measurable_const

theorem Coded.loss_measurable {fit : (Fin n → ℝ) → Bins} (hc : Coded fit)
    (hf : H1Density f) (hv : ∀ X, FreePartition (fit X)) :
    Measurable fun X => histLoss f X (fit X) := by
  classical
  let F := fun X : Fin n → ℝ => fun B : Bins => if FreePartition B then histLoss f X B else 0
  have hm : ∀ B, Measurable fun X => F X B := by
    intro B
    by_cases hb : FreePartition B
    · simpa [F,hb] using measurable_histLoss hf n B hb
    · simp only [F, ite_eq_right hb]
      exact measurable_const
  simpa only [F, ite_eq_left (hv _)] using hc.measurable F hm

def derivativeEnergy (g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, g x ^ 2

theorem energy_nonneg (g : ℝ → ℝ) : 0 ≤ derivativeEnergy g :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem fine_risk (hf : Dens f g) (hb : Valid w B) (hw : 0 < w)
    (hsmall : ∀ e ∈ B, e.2-e.1 ≤ 2*w) (X : Fin n → ℝ) :
    ise f X B ≤ (2*w)^2 * derivativeEnergy g +
      ∑ e ∈ B, massErr f X e.1 e.2 ^ 2 / (e.2-e.1) := by
  unfold derivativeEnergy
  rw [← sum_integral_eq hb.1 (hf.sq 0 1), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hl := (hb.1.proper _ he).2.1
  refine (hf.loss_le (X := X) hl).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.le.trans (hb.2 _ he))
      (hsmall _ he) 2)
    (intervalIntegral.integral_nonneg_of_forall hl.le fun _ => sq_nonneg _)

/-- Comparison with all fine partitions can be applied *after* seeing the sample.
No measurable selection of the auxiliary subdivision is needed. -/
theorem pathwise_bound (hf : Dens f g) (hn : 0 < n) (hw : 0 < w) (hp : 0 ≤ price)
    (hfit : NearMax w δ (lsScore X price) B) {K : ℝ}
    (hK : ∀ C : Bins, Valid w C → (∀ e ∈ C, e.2-e.1 ≤ 2*w) →
      (∑ e ∈ C, massErr f X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ K) :
    histLoss f X B ≤ 2 * ((2*w)^2 * derivativeEnergy g + K) +
      2 * ((price / w + δ) / n) := by
  obtain ⟨C,hc,hs,hr⟩ := exists_fine hfit.valid hw
  rw [hfit.valid.1.histLoss_cont X hf.cont]
  refine (fit_comparison hfit hw hp hn hf.cont hc hr).trans ?_
  have hu := (fine_risk hf hc hw hs X).trans (add_le_add_right (hK _ hc hs) _)
  gcongr

end OracleCount.Penalised
