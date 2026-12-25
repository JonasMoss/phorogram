module

public import CantorBins.StairMoment
import Mathlib.Tactic

/-!
# Closeness of laws at one sample size

`Stage ε μ ν`: the characteristic functions differ by at most `ε` on `[-1/ε, 1/ε]`, and the second
moments differ by at most `ε`. This is what a construction in steps can keep: `ConvergesTo` gives
`Stage ε` for all large `n` (`stage_of_converges`), and `Stage ε` at the sizes `N j` for all large
`j`, for each `ε`, gives `ConvergesAlong` (`converges_of_stage`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins

variable {ε ε' : ℝ} {μ ν ξ : Measure ℝ} {f : ℝ → ℝ}

/-- Two laws are close: characteristic functions and second moments. -/
structure Stage (ε : ℝ) (μ ν : Measure ℝ) : Prop where
  char : ∀ t : ℝ, |t| ≤ 1 / ε → ‖charFun μ t - charFun ν t‖ ≤ ε
  second : |(∫ x, x ^ 2 ∂μ) - ∫ x, x ^ 2 ∂ν| ≤ ε

theorem Stage.weaken (h : Stage ε μ ν) (h0 : 0 < ε) (he : ε ≤ ε') : Stage ε' μ ν :=
  ⟨fun t ht => (h.char t (ht.trans (one_div_le_one_div_of_le h0 he))).trans he, h.second.trans he⟩

theorem Stage.trans (h : Stage ε μ ν) (h' : Stage ε' ν ξ) (h0 : 0 < ε) (h0' : 0 < ε') :
    Stage (ε + ε') μ ξ := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 := h.char t (ht.trans (one_div_le_one_div_of_le h0 (by linarith)))
    have h2 := h'.char t (ht.trans (one_div_le_one_div_of_le h0' (by linarith)))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  · exact (abs_sub_le _ _ _).trans (add_le_add h.second h'.second)

/-- Normal laws with close variances are close. -/
theorem stage_gauss (h0 : 0 < ε) (h1 : ε ≤ 1) {v w : ℝ≥0} (h : |(v : ℝ) - w| ≤ ε ^ 3) :
    Stage ε (gaussianReal 0 v) (gaussianReal 0 w) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have e (v : ℝ≥0) : charFun (gaussianReal 0 v) t = ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal]; push_cast; congr 1; ring
    rw [e, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
      intro a b ha hab
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hab)))]
      have e1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 := Real.add_one_le_exp (-(b - a))
      have e3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e4 := Real.exp_pos (-a)
      rw [e1]; nlinarith
    have ht2 : ε ^ 2 * t ^ 2 ≤ 1 := by
      rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos h0]
      rw [le_div_iff₀ h0, mul_comm] at ht
      exact pow_le_one₀ (by positivity) ht
    have key : |(v : ℝ) - w| * t ^ 2 / 2 ≤ ε := by
      have : |(v : ℝ) - w| * t ^ 2 ≤ ε ^ 3 * t ^ 2 := by gcongr
      nlinarith
    rcases le_total (v : ℝ) w with h2 | h2
    · refine (lip _ _ (by positivity) (by gcongr)).trans ((le_of_eq ?_).trans key)
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_sub_comm]
      refine (lip _ _ (by positivity) (by gcongr)).trans ((le_of_eq ?_).trans key)
      rw [abs_of_nonneg (by linarith)]; ring
  · rw [(_root_.TameBins.gauss_sq v).2, (_root_.TameBins.gauss_sq w).2]
    exact h.trans (pow_le_of_le_one h0.le h1 (by norm_num))

/-! ## From and to convergence -/

theorem char_parts [IsProbabilityMeasure μ] (t : ℝ) : charFun μ t =
    ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) * Complex.I := by
  have i1 : Integrable (fun x => Real.cos (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have i2 : Integrable (fun x => Real.sin (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_sin_le_one _)
  rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_mul_const, ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Characteristic functions are Lipschitz, by the second moment. -/
theorem char_lip [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) (s t : ℝ) :
    ‖charFun μ s - charFun μ t‖ ≤ |s - t| * (1 + ∫ x, x ^ 2 ∂μ) := by
  have i (t : ℝ) : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have i1 : Integrable (fun x => 1 + x ^ 2) μ := (integrable_const 1).add h
  rw [charFun_apply_real, charFun_apply_real, ← integral_sub (i s) (i t)]
  refine (norm_integral_le_of_norm_le (i1.const_mul |s - t|) (ae_of_all _ fun x => ?_)).trans
    (le_of_eq ?_)
  · have e : Complex.exp (s * x * Complex.I) - Complex.exp (t * x * Complex.I) =
        Complex.exp (t * x * Complex.I) * (Complex.exp (Complex.I * ((s - t) * x : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]; congr 2
      · push_cast; ring
      · ring
    rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  · rw [integral_const_mul, integral_add (integrable_const _) h]; simp

/-- **Convergence gives closeness** for all large sample sizes. -/
theorem stage_of_converges (hp : ∀ n, IsProbabilityMeasure (samples f n))
    [IsProbabilityMeasure ν] {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (h : ConvergesTo f Y ν)
    (hY : ∀ n, Integrable (fun X => Y n X ^ 2) (samples f n)) (hν : Integrable (fun x => x ^ 2) ν)
    (h0 : 0 < ε) : ∀ᶠ n in atTop, Stage ε ((samples f n).map (Y n)) ν := by
  have hm := h.1
  have hP (n) : IsProbabilityMeasure ((samples f n).map (Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n)).2 (hp n)
  have e2 (n) : ∫ x, x ^ 2 ∂(samples f n).map (Y n) = ∫ X, Y n X ^ 2 ∂samples f n :=
    integral_map (hm n) (by fun_prop)
  have hY' (n) : Integrable (fun x => x ^ 2) ((samples f n).map (Y n)) :=
    (integrable_map_measure (by fun_prop) (hm n)).2 (hY n)
  have l2 : Tendsto (fun n => ∫ x, x ^ 2 ∂(samples f n).map (Y n)) atTop (𝓝 (∫ x, x ^ 2 ∂ν)) := by
    simp only [e2]; exact h.2 _ (continuous_pow 2) ⟨1, fun z => by simp⟩
  have lc (t : ℝ) : Tendsto (fun n => charFun ((samples f n).map (Y n)) t) atTop
      (𝓝 (charFun ν t)) := by
    simp only [char_parts]
    have b {φ : ℝ → ℝ} (hφ : Continuous φ) (h1 : ∀ x, |φ x| ≤ 1) :
        Tendsto (fun n => ∫ x, φ x ∂(samples f n).map (Y n)) atTop (𝓝 (∫ x, φ x ∂ν)) := by
      simp only [integral_map (hm _) hφ.aestronglyMeasurable]
      exact h.2 φ hφ ⟨1, fun z => (h1 z).trans (by simp; positivity)⟩
    exact ((Complex.continuous_ofReal.tendsto _).comp (b (by fun_prop) fun x =>
      Real.abs_cos_le_one _)).add (((Complex.continuous_ofReal.tendsto _).comp (b (by fun_prop)
        fun x => Real.abs_sin_le_one _)).mul_const _)
  -- a finite net
  set M := 2 + ∫ x, x ^ 2 ∂ν
  have hM : 0 < M := by have : 0 ≤ ∫ x, x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg x
                        positivity
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_Icc (a := -(1 / ε)) (b := 1 / ε)).totallyBounded (ε / (3 * M)) (by positivity)
  have l3 : ∀ᶠ n in atTop, ∀ t ∈ T, ‖charFun ((samples f n).map (Y n)) t - charFun ν t‖ < ε / 3 :=
    (eventually_all_finite hT).2 fun t _ => by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 (lc t)).eventually_lt_const
        (show (0 : ℝ) < ε / 3 by positivity)
      exact this
  have l4 := (l2.eventually_lt_const (lt_add_one _))
  have l5 := Metric.tendsto_nhds.1 l2 ε h0
  filter_upwards [l3, l4, l5] with n h3 h4 h5
  refine ⟨fun t ht => ?_, by rw [Real.dist_eq] at h5; exact h5.le⟩
  obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 (hcov (abs_le.1 ht))
  rw [Metric.mem_ball, Real.dist_eq] at hst
  have k1 := char_lip (hY' n) t s
  have k2 := char_lip hν s t
  have k3 := h3 s hs
  have k4 : |t - s| * M ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_right hst.le hM.le).trans (le_of_eq ?_)
    field_simp
  have k5 : |t - s| * (1 + ∫ x, x ^ 2 ∂(samples f n).map (Y n)) ≤ |t - s| * M := by
    gcongr; simp only [M]; linarith
  have k6 : |s - t| * (1 + ∫ x, x ^ 2 ∂ν) ≤ |t - s| * M := by
    rw [abs_sub_comm]; gcongr; simp only [M]; linarith
  calc _ ≤ ‖charFun ((samples f n).map (Y n)) t - charFun ((samples f n).map (Y n)) s‖ +
        ‖charFun ((samples f n).map (Y n)) s - charFun ν s‖ + ‖charFun ν s - charFun ν t‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (charFun ν s) _).trans ?_
          gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith

/-- **Closeness at the sizes `N j` gives convergence.** -/
theorem converges_of_stage (hp : ∀ n, IsProbabilityMeasure (samples f n))
    [IsProbabilityMeasure ν] {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {N : ℕ → ℕ}
    (hm : ∀ n, AEMeasurable (Y n) (samples f n))
    (hY : ∀ n, Integrable (fun X => Y n X ^ 2) (samples f n)) (hν : Integrable (fun x => x ^ 2) ν)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Stage ε ((samples f (N j)).map (Y (N j))) ν) :
    ConvergesAlong N f Y ν := by
  refine ⟨hm, fun φ hφ ⟨C, hC⟩ => ?_⟩
  let g : ℝ → Fin 1 → ℝ := fun x _ => x
  have hg : Measurable g := by unfold g; fun_prop
  have hP : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have key := FlatPiece.vec_quad (P := fun j => samples f (N j)) (ν := ν.map g)
    (Y := fun j X => g (Y (N j) X)) (fun j => hg.comp_aemeasurable (hm _)) (fun t => ?_)
    (fun j _ => hY _) (fun _ => ?_) (fun _ => ?_) (φ := fun z => φ (z 0)) (by fun_prop) (C := C) ?_
  · rw [integral_map hg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at key
    exact key
  · have hc : Continuous fun z : Fin 1 → ℝ =>
        Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        continuous_const)
    rw [integral_map hg.aemeasurable hc.aestronglyMeasurable]
    have e1 : ∫ x, Complex.exp ((∑ k, g x k * t k : ℝ) * Complex.I) ∂ν = charFun ν (t 0) := by
      rw [charFun_apply_real]; simp [g, mul_comm]
    have e2 (j) : ∫ X, Complex.exp ((∑ k, g (Y (N j) X) k * t k : ℝ) * Complex.I) ∂samples f (N j) =
        charFun ((samples f (N j)).map (Y (N j))) (t 0) := by
      rw [charFun_apply_real, integral_map (hm _) (by fun_prop)]; simp [g, mul_comm]
    simp only [e1, e2]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : 0 < min (ε / 2) (1 / (|t 0| + 1)) := by positivity
    filter_upwards [h _ h1] with j hj
    rw [dist_eq_norm]
    refine (hj.char _ ?_).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
    rw [le_div_iff₀ h1]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  · rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) hg.aemeasurable]
    exact hν
  · rw [integral_map hg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h _ (half_pos hε)] with j hj
    have := hj.second
    rw [integral_map (hm _) (by fun_prop)] at this
    exact this.trans_lt (half_lt_self hε)
  · intro z
    refine (hC _).trans ?_
    have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
    gcongr
    exact norm_le_pi_norm z 0

end CantorBins.Stair
