module
public import Penalised.FastPressureDominated
import Mathlib.Tactic

/-! The Gaussian scale-score formula for any bounded measurable statistic. No regularity of the optimiser is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureScore
open Real MeasureTheory Set Filter Topology MarkedBase PressureGaussian PressureDominated
open scoped Classical

variable {m : ℕ} {t : ℝ} {g : Vec m → ℝ}

structure Statistic (g : Vec m → ℝ) : Prop where
  meas : Measurable g
  bounded : ∃ M : ℝ, ∀ x, |g x| ≤ M

theorem has_deriv (hg : Statistic g) (ht : 0 < t) :
    HasDerivAt (PressureGaussian.mean g) (∫ x, dx t x * g x) t := by
  have hm := hg.meas
  obtain ⟨M,hM⟩ := hg.bounded
  let f := fun a : ℝ => fun x : Vec m => PressureGaussian.pdf a x * g x
  let f' := fun a : ℝ => fun x : Vec m => dx a x * g x
  have hf (a : ℝ) : AEStronglyMeasurable (f a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold f PressureGaussian.pdf PressureGaussian.energy
    fun_prop
  have hi : Integrable (f t) := by
    refine ((integrable_pdf m ht).mul_const M).mono' (hf t) (Eventually.of_forall fun x => ?_)
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (PressureGaussian.positive _ ht _)]
    exact mul_le_mul_of_nonneg_left (hM x) (PressureGaussian.positive _ ht _).le
  have hf' : AEStronglyMeasurable (f' t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold f' dx PressureGaussian.pdf PressureGaussian.energy
    fun_prop
  have hwide := ((integrable_pdf m (show 0 < 4*t by positivity)).const_mul (factor m t)).mul_const M
  have hs : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') hs
    (Eventually.of_forall hf) hi hf' (by
      filter_upwards with x a ha
      unfold f'
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (dominate ht ha x) (hM x) (abs_nonneg _)
        ((abs_nonneg _).trans (dominate ht ha x))) hwide (by
      filter_upwards with x a ha
      exact (derivative ((half_pos ht).trans ha.1) x).mul_const _)
  refine hd.2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with a ha
  exact change_var ha g

def score (z : Vec m) := ∑ i, ((z i)^2 - 1)

def corr (g : Vec m → ℝ) (t : ℝ) := ∫ z, g (t • z) * score z ∂PressureGaussian.law m

theorem identity (hg : Statistic g) (ht : 0 < t) :
    DifferentiableAt ℝ (PressureGaussian.mean g) t ∧ t * deriv (PressureGaussian.mean g) t = corr g t := by
  have hd := has_deriv hg ht
  refine ⟨hd.differentiableAt,?_⟩
  let w := fun x => g x * (PressureGaussian.energy x/t^2 - m)
  have hw : corr g t = PressureGaussian.mean w t := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [show w (t • z) = g (t • z) * (PressureGaussian.energy z - m) by
      simp [w,energy_smul,ht.ne']]
    simp [score,PressureGaussian.energy,Finset.sum_sub_distrib]
  rw [hd.deriv,hw,change_var ht,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold w dx
  field_simp


theorem integrable_corr (hg : Statistic g) (t : ℝ) :
    Integrable (fun z => g (t • z) * score z) (PressureGaussian.law m) := by
  have h : Integrable (score (m := m)) (PressureGaussian.law m) := by
    have hi := ProbabilityTheory.IsGaussian.memLp_two_id (μ := ProbabilityTheory.gaussianReal 0 1)
    have h₂ : Integrable (fun z : ℝ => z^2 - 1) (ProbabilityTheory.gaussianReal 0 1) := by
      simp_rw [sq]
      exact (hi.integrable_mul hi).sub (integrable_const (1:ℝ))
    exact integrable_finsetSum _ fun i _ => integrable_comp_eval
      (μ := fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1) (i := i) h₂
  obtain ⟨M,hM⟩ := hg.bounded
  refine h.bdd_mul (hg.meas.comp (show Measurable (fun z : Vec m => t • z) by fun_prop)).aestronglyMeasurable
    (c := M) (Eventually.of_forall fun z => ?_)
  simpa using hM (t • z)

open PressureTuple PressureScale PressureSlope

/-- The dimension, statistic and its bound may all vary with the central price. -/
theorem of_score {d : ℝ → ℕ} {G : ∀ p, Vec (d p) → ℝ} {R : Pool}
    (hs : ∀ᶠ p in atTop, Statistic (G p))
    (he : Endpoints R (fun p => PressureGaussian.mean (G p)))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ p in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      |corr (G p) t| ≤ ε) :
    Shape (F R) (j R) := by
  apply of_derivative he
  intro ε hε
  filter_upwards [hs,hc _ hε,eventually_ge_atTop (4:ℝ)] with p hg hi hp t ht
  have ht' := (PressureWindow.window hp).1.trans_le ht.1
  obtain ⟨hd,h⟩ := identity hg ht'
  exact ⟨hd,by rw [h]; exact hi t ht⟩

end OracleCount.Penalised.Extreme.Fast.PressureScore
