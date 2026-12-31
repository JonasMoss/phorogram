module
public import FactorFour.Gain
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Histograms with a fixed number of fitted bins, scored by likelihood.
See oracle/entries/bin-number.md, Theorem 1. The cuts are chosen by the plain likelihood. The
fitted histogram is then mixed with the uniform density with weight 1/n, for the loss, the test
score and the training score, because an empty bin would make the loss infinite. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

/-- The Kullback-Leibler divergence on [0,1] of g from f. -/
def kl (f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x * Real.log (f x / g x)

/-- The likelihood training score, minus the mean log density of the observations. -/
def logScore (X : Fin n → ℝ) (g : ℝ → ℝ) : ℝ := -((∑ i, Real.log (g (X i))) / n)

/-- The mean of the likelihood score of a fixed g on new data. -/
def logTest (f g : ℝ → ℝ) : ℝ := -∫ x in (0:ℝ)..1, f x * Real.log (g x)

/-- The mixture of g with the uniform density, which has weight 1/n. -/
def mix (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (1 - 1/n) * g x + 1/n

/-- The best k-bin histogram for the Kullback-Leibler loss is unique and well determined. -/
abbrev BestLogCuts (f : ℝ → ℝ) (k : ℕ) (w : ℝ) (s : Fin (k+1) → ℝ) : Prop :=
  BestFor (fun t : Fin (k+1) → ℝ => kl f (average f t)) w s

/-- A measurable choice of cuts whose plain likelihood score is within e of the best. -/
abbrev LogFits (w e : ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : Prop :=
  FitsFor (fun X t => logScore X (fitted X t)) w e T

/-- The expected loss of the fitted histogram, after mixing. -/
def meanLogLoss (f : ℝ → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, kl f (mix n (fitted X (T X))) ∂sampleLaw f n

/-- The expected gap between test and training score of the fitted histogram, after mixing. -/
def meanLogGap (f : ℝ → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, (logTest f (mix n (fitted X (T X))) - logScore X (mix n (fitted X (T X))))
    ∂sampleLaw f n

/-! ### Formulas -/

/-- Every point of [0,1) lies in a bin. -/
theorem exists_bin (ht : t ∈ Cuts k w) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ i : Fin k, x ∈ Ico (t i.castSucc) (t i.succ) := by
  by_contra! h
  have hj (j : Fin (k+1)) : t j ≤ x := by
    induction j using Fin.induction with
    | zero => rw [ht.1]; exact hx.1
    | succ i hi => exact not_lt.mp fun hl => h i ⟨hi,hl⟩
  have := hj (Fin.last k)
  rw [ht.2.1] at this
  linarith [hx.2]

theorem log_step (hm : Monotone t) (c : Fin k → ℝ) (x : ℝ) :
    Real.log (step t c x) = step t (fun i => Real.log (c i)) x := by
  by_cases h : ∃ i : Fin k, x ∈ Ico (t i.castSucc) (t i.succ)
  · obtain ⟨i,hi⟩ := h
    rw [step_eq hm c hi,step_eq hm _ hi]
  · push Not at h
    have h0 (c : Fin k → ℝ) : step t c x = 0 :=
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _
    rw [h0,h0,Real.log_zero]

/-- The heights after mixing. -/
def mixed (n : ℕ) (c : Fin k → ℝ) (i : Fin k) : ℝ := (1 - 1/n) * c i + 1/n

theorem mix_step (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (c : Fin k → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : mix n (step t c) x = step t (mixed n c) x := by
  obtain ⟨i,hi⟩ := exists_bin ht hx
  rw [mix,step_eq (mono hw ht) c hi,step_eq (mono hw ht) _ hi,mixed]

theorem ae_Ico : ∀ᵐ x : ℝ, x ∈ uIoc (0:ℝ) 1 → x ∈ Ico (0:ℝ) 1 := by
  filter_upwards [Measure.ae_ne volume 1] with x h1 hx
  rw [uIoc_of_le zero_le_one] at hx
  exact ⟨hx.1.le,hx.2.lt_of_ne h1⟩

theorem logTest_step (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) {c : Fin k → ℝ}
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ico (0:ℝ) 1, g x = step t c x) :
    logTest f g = -∑ i, Real.log (c i) * mass f t i := by
  rw [logTest,intervalIntegral.integral_congr_ae (g := fun x => step t (fun i => Real.log (c i)) x * f x)
    (ae_Ico.mono fun x hx h => by rw [hg x (hx h),log_step (mono hw ht),mul_comm]),
    integral_step_mul hw ht _ hf.h1.ac.continuousOn.intervalIntegrable]
  rfl

theorem logScore_step (hw : 0 ≤ w) (ht : t ∈ Cuts k w) {c : Fin k → ℝ} {X : Fin n → ℝ}
    {g : ℝ → ℝ} (hg : ∀ i, g (X i) = step t c (X i)) :
    logScore X g = -∑ i, Real.log (c i) * freq X t i := by
  rw [logScore,← mean_step]
  simp only [hg,log_step (mono hw ht)]

/-- The loss is the test score plus a constant. -/
theorem kl_step (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {g : ℝ → ℝ} (hg : ∀ x ∈ Ico (0:ℝ) 1, g x = step t c x) :
    kl f g = logTest f g + ∫ x in (0:ℝ)..1, f x * Real.log (f x) := by
  have hC := hf.h1.ac.continuousOn
  have hu : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h1 : IntervalIntegrable (fun x => f x * Real.log (f x)) volume 0 1 :=
    (hC.mul (hC.log fun x hx => (hf.pos x (hu ▸ hx)).ne')).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => f x * Real.log (g x)) volume 0 1 := by
    have : IntervalIntegrable (fun x => step t (fun i => Real.log (c i)) x * f x) volume 0 1 := by
      simp_rw [step_mul]
      exact int_sum fun i _ => integrable_ind (hC.intervalIntegrable.const_mul _)
    refine this.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_Ico.mono fun x hx h => ?_))
    change _ = f x * Real.log (g x)
    rw [hg x (hx h),log_step (mono hw ht),mul_comm]
  rw [kl,logTest,neg_add_eq_sub,← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr_ae (ae_Ico.mono fun x hx h => ?_)
  obtain ⟨i,hi⟩ := exists_bin ht (hx h)
  have h3 : g x = c i := (hg x (hx h)).trans (step_eq (mono hw ht) c hi)
  rw [h3,Real.log_div (hf.pos x ⟨(hx h).1,(hx h).2.le⟩).ne' (hc i).ne']
  ring

end OracleCount.FactorFour
