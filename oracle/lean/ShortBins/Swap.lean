import SampleMenu.Stein
import CountClt.Efron
import ShortBins.Split
import Mathlib.Tactic

/-! # The variance of a statistic with a bound on the effect of one observation

`stein_sum`: if putting in one new observation k raises Z by at most H k, a function of the new
sample, then Var Z ≤ ∑ E (H k)². -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk

variable {n : ℕ} {f g : ℝ → ℝ}

theorem replace_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Function.update p.1 k (p.2 k))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have h := (measurePreserving_fst (μ := Measure.pi fun _ : Fin n => ν)
    (ν := Measure.pi fun _ : Fin n => ν)).comp (CLT.swapOn_preserving (fun _ : Fin n => ν) {k})
  have e : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Function.update p.1 k (p.2 k)) =
      Prod.fst ∘ CLT.swapOn {k} := funext fun p => (CLT.swapOn_singleton k p).symm
  rw [e]; exact h

theorem stein_sum (ν : Measure ℝ) [IsProbabilityMeasure ν] {Z : (Fin n → ℝ) → ℝ}
    (hZ : Measurable Z) {M : ℝ} (hM : ∀ X, |Z X| ≤ M) {H : Fin n → (Fin n → ℝ) → ℝ}
    (hH : ∀ k, Measurable (H k)) (hi : ∀ k, Integrable (fun X => H k X^2) (Measure.pi fun _ => ν))
    (h0 : ∀ k X, 0 ≤ H k X)
    (h : ∀ k X y, Z (Function.update X k y) - Z X ≤ H k (Function.update X k y)) :
    variance Z (Measure.pi fun _ => ν) ≤ ∑ k, ∫ X, H k X^2 ∂(Measure.pi fun _ => ν) := by
  refine (SampleMenu.efron_stein ν hZ hM).trans (Finset.sum_le_sum fun k _ => ?_)
  have hp := replace_law (n := n) ν k
  have e : ∫ X, H k X^2 ∂(Measure.pi fun _ => ν) = ∫ p, H k (Function.update p.1 k (p.2 k))^2
      ∂((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν)) := by
    have := integral_map (μ := (Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν))
      hp.measurable.aemeasurable ((hH k).pow_const 2).aestronglyMeasurable
    rwa [hp.map_eq] at this
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hp.integrable_comp_of_integrable (hi k)) (ae_of_all _ fun p => ?_)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (h _ _ _) (h0 _ _)) 2

/-- The probability of a bin. -/
theorem law_bin (hD : Dens f g) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    (densLaw f).real (Ico a b) = prim f b - prim f a := by
  have := hD.prob
  have he : Ico a b = Iio b \ Iio a := by ext x; simp
  rw [he, measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio,
    law_left hD (h0.trans hab) h1, law_left hD h0 (hab.trans h1)]

theorem law_bin_ge (hD : Dens f g) {a b c : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x) : c*(b-a) ≤ (densLaw f).real (Ico a b) := by
  rw [law_bin hD h0 hab h1, prim_sub hD.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hab (intervalIntegrable_const (c := c))
    (hD.cont.intervalIntegrable _ _) fun x hx => hc x ⟨h0.trans hx.1, hx.2.trans h1⟩
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- Two observations are in the same set with probability P². -/
theorem two_in (ν : Measure ℝ) [IsProbabilityMeasure ν] {s : Set ℝ} (hs : MeasurableSet s)
    {i j : Fin n} (h : i ≠ j) :
    ∫ X, s.indicator (1 : ℝ → ℝ) (X i) * s.indicator (1 : ℝ → ℝ) (X j) ∂(Measure.pi fun _ : Fin n => ν) =
      ν.real s^2 := by
  have hm : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  have hI : IndepFun (fun X : Fin n → ℝ => s.indicator (1 : ℝ → ℝ) (X i))
      (fun X : Fin n → ℝ => s.indicator (1 : ℝ → ℝ) (X j)) (Measure.pi fun _ : Fin n => ν) :=
    (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => s.indicator (1 : ℝ → ℝ))
      fun _ => hm.aemeasurable).indepFun h
  have e (i : Fin n) : ∫ X, s.indicator (1 : ℝ → ℝ) (X i) ∂(Measure.pi fun _ : Fin n => ν) =
      ν.real s := by
    have := integral_map (μ := Measure.pi fun _ : Fin n => ν) (φ := fun X => X i)
      (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq, integral_indicator_one hs] at this
    exact this.symm
  have h1 := hI.integral_fun_mul_eq_mul_integral (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hm.comp (measurable_pi_apply j)).aestronglyMeasurable
  rw [e, e, ← pow_two] at h1
  exact h1

end OracleCount.ShortBins
