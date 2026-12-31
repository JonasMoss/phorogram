import FactorFour.Main
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # The gap when the cuts are fixed

If the cuts of a histogram do not depend on the sample, the expected gap between test and training
score is exactly twice the extra loss caused by fitting the heights (`gap_fixed`). It is twice the
sum of m(1-m)/(n l) over the bins, with m the mass and l the length of a bin (`gap_value`). The mean of AIC's
correction is 1 - 1/n times this (`aic_mean`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.FactorFour.FixedCuts
open GeneralPilot SharpRisk
variable {n k : ℕ} {w : ℝ} {f : ℝ → ℝ} {s : Fin (k+1) → ℝ}

/-- At the fixed cuts the gain of the training score is the extra loss, for each sample. -/
theorem gain_risk (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (X : Fin n → ℝ) :
    gain f s X s = risk f s X s ∧
      risk f s X s = ∑ i, (freq X s i - mass f s i)^2 / width s i := by
  have ha : loss f (average f s) = test f (average f s) + ∫ x in (0:ℝ)..1, f x^2 := loss_step hf _ _
  have hb : test f (average f s) = ∑ i, -(mass f s i^2 / width s i) := by
    rw [average, test_step hw.le hs hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := width_pos hw hs i
    change (mass f s i / width s i)^2 * width s i - 2*(mass f s i / width s i * mass f s i) = _
    field_simp; ring
  have hc : score X (average f s) =
      ∑ i, (mass f s i^2 - 2 * mass f s i * freq X s i) / width s i := by
    rw [average, score_step hw.le hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := width_pos hw hs i
    change (mass f s i / width s i)^2 * width s i - 2*(mass f s i / width s i * freq X s i) = _
    field_simp
  have e1 : risk f s X s = ∑ i, (freq X s i - mass f s i)^2 / width s i := by
    rw [risk, ha, hb, loss_fitted hf hw hs, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, e1⟩
  rw [e1, gain, hc, score_fitted hw hs, sub_neg_eq_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **With fixed cuts the factor is two.** For every n, the mean gap is twice the mean extra loss. -/
theorem gap_fixed (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n) :
    meanGap (n := n) f (fun _ => s) =
      2 * (meanLoss (n := n) f (fun _ => s) - loss f (average f s)) := by
  rw [gap_eq hf hw hs hn measurable_const fun _ => hs, ← risk_eq hf hw measurable_const fun _ => hs]
  have : meanGain (n := n) f s (fun _ => s) = meanRisk f s (fun _ => s) :=
    integral_congr_ae (ae_of_all _ fun X => (gain_risk hf hw hs X).1)
  rw [this]; ring

/-- **Its value.** -/
theorem gap_value (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n) :
    meanGap (n := n) f (fun _ => s) =
      2 / n * ∑ i, mass f s i * (1 - mass f s i) / width s i := by
  have hD := hf.h1.dens
  rw [gap_fixed hf hw hs hn, ← risk_eq hf hw measurable_const fun _ => hs, meanRisk]
  simp_rw [fun X : Fin n → ℝ => (gain_risk hf hw hs X).2]
  have e (i : Fin k) (X : Fin n → ℝ) : (freq X s i - mass f s i)^2 =
      massErr (ext f) X (s i.castSucc) (s i.succ)^2 := by
    rw [mass_eq hf hw.le hs]; rfl
  have hle (i : Fin k) := mono hw.le hs (Fin.castSucc_le_succ i)
  have hv (i : Fin k) := hD.mass_var (n := n) hn (mem01 hw.le hs i.castSucc).1 (hle i)
    (mem01 hw.le hs i.succ).2
  have hq (i : Fin k) := mass_var_eq hD hn (mem01 hw.le hs i.castSucc).1 (hle i)
    (mem01 hw.le hs i.succ).2
  simp only [hf.h1.law_ext] at hv hq
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (hv i).1.div_const _, mul_comm (2:ℝ), Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, hq i, mass_eq hf hw.le hs, F]
  ring

/-- AIC's correction for least squares, computed from the sample. -/
def aic (X : Fin n → ℝ) (s : Fin (k+1) → ℝ) : ℝ :=
  2 / n * ∑ i, freq X s i * (1 - freq X s i) / width s i

/-- **AIC is right for fixed cuts**, up to the factor 1 - 1/n. -/
theorem aic_mean (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n) :
    ∫ X : Fin n → ℝ, aic X s ∂sampleLaw f n = (1 - 1/n) * meanGap (n := n) f (fun _ => s) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := hf.prob
  have hD := hf.h1.dens
  have hi (i : Fin k) : Integrable (fun X : Fin n → ℝ => freq X s i) (sampleLaw f n) := by
    simp only [freq_cdf hw.le hs]
    exact (left_int hf _).sub (left_int hf _)
  have hm (i : Fin k) : (∫ X : Fin n → ℝ, freq X s i ∂sampleLaw f n) = mass f s i := by
    simp only [freq_cdf hw.le hs]
    rw [integral_sub (left_int hf _) (left_int hf _), left_mean hf hn (mem01 hw.le hs _),
      left_mean hf hn (mem01 hw.le hs _), mass_eq hf hw.le hs]
  have e (i : Fin k) (X : Fin n → ℝ) : (freq X s i - mass f s i)^2 =
      massErr (ext f) X (s i.castSucc) (s i.succ)^2 := by
    rw [mass_eq hf hw.le hs]; rfl
  have hle (i : Fin k) := mono hw.le hs (Fin.castSucc_le_succ i)
  have hv (i : Fin k) := (hD.mass_var (n := n) hn (mem01 hw.le hs i.castSucc).1 (hle i)
    (mem01 hw.le hs i.succ).2).1
  have hq (i : Fin k) := mass_var_eq hD hn (mem01 hw.le hs i.castSucc).1 (hle i)
    (mem01 hw.le hs i.succ).2
  simp only [hf.h1.law_ext, ← e] at hv hq
  have e2 (i : Fin k) (X : Fin n → ℝ) : freq X s i * (1 - freq X s i) / width s i =
      ((1 - 2*mass f s i) * freq X s i + mass f s i^2 - (freq X s i - mass f s i)^2) / width s i := by
    ring
  have h1 (i : Fin k) : Integrable (fun X : Fin n → ℝ => (1 - 2*mass f s i) * freq X s i +
      mass f s i^2) (sampleLaw f n) := ((hi i).const_mul (1 - 2*mass f s i)).add (integrable_const (mass f s i^2))
  have h2 (i : Fin k) : Integrable (fun X : Fin n → ℝ => ((1 - 2*mass f s i) * freq X s i +
      mass f s i^2 - (freq X s i - mass f s i)^2) / width s i) (sampleLaw f n) :=
    ((h1 i).sub (hv i)).div_const (width s i)
  rw [gap_value hf hw hs hn]
  simp only [aic, e2]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h2 i]
  have key : ∀ A B c d : ℝ, A = d * B → c * A = d * (c * B) := fun A B c d h => by rw [h]; ring
  refine key _ _ _ _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, integral_sub (h1 i) (hv i), integral_add ((hi i).const_mul _) (integrable_const _),
    integral_const_mul, hm i, hq i, integral_const, probReal_univ, one_smul, mass_eq hf hw.le hs, F]
  ring

end OracleCount.FactorFour.FixedCuts
