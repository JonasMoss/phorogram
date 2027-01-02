import TautString.Chernoff
import Greedy.NoiseReflect
import Mathlib.Tactic

/-! # The mean of the maximum of W(t) - t²

X is a two-sided Brownian motion, built from two paths. Z is the maximum point of X(t) - t².
Brownian scaling gives s E X(Z) - s⁴ E Z² ≤ E X(Z) - E Z² for all s > 0. The two sides are equal
at s = 1, so E X(Z) = 4 E Z² (`four`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

/-- Two independent Brownian paths. -/
abbrev two : Measure (Path × Path) := wiener.prod wiener

/-- The two-sided Brownian motion. -/
def X (t : ℝ) (p : Path × Path) : ℝ := later 0 t.toNNReal p.1 + later 0 (-t).toNNReal p.2

theorem later_zero (W : Path) : later 0 0 W = 0 := by simp [later]

theorem later_measurable (t : ℝ≥0) : Measurable (later 0 t) :=
  (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem X_cont (p : Path × Path) : Continuous (X · p) :=
  ((later_cont 0 p.1).comp continuous_real_toNNReal).add
    ((later_cont 0 p.2).comp (continuous_real_toNNReal.comp continuous_neg))

theorem X_zero (p : Path × Path) : X 0 p = 0 := by simp [X, later_zero]

theorem X_right {t : ℝ} (ht : 0 ≤ t) (p : Path × Path) : X t p = later 0 t.toNNReal p.1 := by
  simp [X, Real.toNNReal_of_nonpos (neg_nonpos.2 ht), later_zero]

theorem X_left {t : ℝ} (ht : t ≤ 0) (p : Path × Path) : X t p = later 0 (-t).toNNReal p.2 := by
  simp [X, Real.toNNReal_of_nonpos ht, later_zero]

/-- The first or the second path is a Brownian motion on the product space. -/
theorem lift_brownian {f : Path × Path → Path} (hf : MeasurePreserving f two wiener) :
    IsBrownianReal (fun t p => later 0 t (f p)) two := by
  have h := later_brownian 0
  refine { hasLaw := fun I => ?_, cont := ae_of_all _ fun p => later_cont 0 _ }
  exact (h.hasLaw I).comp ⟨hf.measurable.aemeasurable, hf.map_eq⟩

theorem two_indep : IndepFun (fun (p : Path × Path) t => later 0 t p.1)
    (fun (p : Path × Path) t => later 0 t p.2) two :=
  indepFun_prod (X := fun W t => later 0 t W) (Y := fun W t => later 0 t W)
    (measurable_pi_iff.2 later_measurable) (measurable_pi_iff.2 later_measurable)

theorem exists_top : ∃ Z : Path × Path → ℝ, ∀ᵐ p ∂two, ∀ t, X t p - t^2 ≤ X (Z p) p - (Z p)^2 := by
  have h := argmax_unique (lift_brownian measurePreserving_fst) (lift_brownian measurePreserving_snd)
    two_indep
  classical
  refine ⟨fun p => if h : ∃ z, ∀ t, X t p - t^2 ≤ X z p - z^2 then h.choose else 0, ?_⟩
  filter_upwards [h] with p hp
  have h1 : ∃ z, ∀ t, X t p - t^2 ≤ X z p - z^2 := hp.exists
  rw [dite_eq_left h1]
  exact h1.choose_spec

/-- The maximum point of X(t) - t². -/
def Z : Path × Path → ℝ := exists_top.choose

theorem Z_top : ∀ᵐ p ∂two, ∀ t, X t p - t^2 ≤ X (Z p) p - (Z p)^2 := exists_top.choose_spec

theorem Z_spec : MemLp Z 2 two ∧ tautG = 4^(2/3:ℝ) * ∫ p, Z p^2 ∂two := by
  have h1 := lift_brownian measurePreserving_fst
  have h2 := lift_brownian measurePreserving_snd
  obtain ⟨a, -, b⟩ := peak_variance (twoSided_peak h1 h2 two_indep) (Z := Z) Z_top
  obtain ⟨c, d⟩ := chernoff_constant h1 h2 two_indep (Z := Z) Z_top
  refine ⟨c, ?_⟩
  rw [d, variance_of_integral_eq_zero c.aemeasurable
    (peak_variance (twoSided_peak h1 h2 two_indep) (Z := Z) Z_top).2.1]

theorem Z_law (u : ℝ) : ∀ᵐ p ∂two, Z p ≠ u := by
  obtain ⟨hm, h⟩ := argmax_law (lift_brownian measurePreserving_fst)
    (lift_brownian measurePreserving_snd) two_indep (Z := Z) Z_top
  obtain ⟨h1, h2⟩ := h u
  have a1 : NullMeasurableSet {p | u < Z p} two := nullMeasurableSet_lt aemeasurable_const hm
  have a2 : NullMeasurableSet {p | Z p < u} two := nullMeasurableSet_lt hm aemeasurable_const
  have h3 : two.real ({p | u < Z p} ∪ {p | Z p < u}) = 1 := by
    rw [measureReal_union₀ a2 (Disjoint.aedisjoint (disjoint_left.2 fun p h5 h6 =>
      lt_asymm (show u < Z p from h5) h6)), h1, h2]; ring
  have h4 : ({p | u < Z p} ∪ {p | Z p < u})ᶜ = {p | ¬ Z p ≠ u} := by
    ext p; simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, not_not]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  rw [ae_iff, ← h4, ← measureReal_eq_zero_iff, measureReal_compl₀ (a1.union a2), h3, probReal_univ,
    sub_self]

/-! ### The supremum over the rational numbers -/

/-- The largest value of x(t) + y(-t) - t² over rational t, as a function of two paths. -/
def Top (x y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ q : ℚ, ENNReal.ofReal (x (q:ℝ).toNNReal + y (-(q:ℝ)).toNNReal - (q:ℝ)^2)

theorem Top_measurable : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => Top p.1 p.2 := by
  unfold Top
  fun_prop

theorem le_sup_rat {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    ENNReal.ofReal (F t) ≤ ⨆ q : ℚ, ENNReal.ofReal (F q) := by
  refine le_of_forall_lt fun a ha => ?_
  have ho : IsOpen {s | a < ENNReal.ofReal (F s)} :=
    isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hF)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, ha⟩
  exact lt_of_lt_of_le hq (le_iSup (fun q : ℚ => ENNReal.ofReal (F q)) q)

/-- A path run at another speed. -/
def fast (c : ℝ≥0) (W : Path) (t : ℝ≥0) : ℝ := (√(c:ℝ))⁻¹ * later 0 (c*t) W

theorem fast_measurable (c : ℝ≥0) : Measurable (fast c) :=
  measurable_pi_iff.2 fun _ => (later_measurable _).const_mul _

/-- All Brownian paths have the same law. -/
theorem fast_law {c : ℝ≥0} (hc : c ≠ 0) :
    wiener.map (fast c) = wiener.map fun W t => later 0 t W := by
  have h := later_brownian 0
  have h' : IsBrownianReal (fun t W => fast c W t) wiener := h.smul hc
  have hm : Measurable fun (W : Path) t => later 0 t W := measurable_pi_iff.2 later_measurable
  have i1 : IsProbabilityMeasure (wiener.map (fast c)) :=
    (Measure.isProbabilityMeasure_map_iff (fast_measurable c).aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (wiener.map fun (W : Path) t => later 0 t W) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun I => BrownianReal.projectiveFamily I) (fun I => ?_)
    fun I => ?_
  · rw [Measure.map_map (by fun_prop) (fast_measurable c)]; exact (h'.hasLaw I).map_eq
  · rw [Measure.map_map (by fun_prop) hm]; exact (h.hasLaw I).map_eq

theorem Top_scale {c : ℝ≥0} (hc : c ≠ 0) : ∫⁻ p, Top (fast c p.1) (fast c p.2) ∂two =
    ∫⁻ p, Top (fun t => later 0 t p.1) (fun t => later 0 t p.2) ∂two := by
  have hm : Measurable fun (W : Path) t => later 0 t W := measurable_pi_iff.2 later_measurable
  have e {g : Path → ℝ≥0 → ℝ} (hg : Measurable g) : ∫⁻ p, Top (g p.1) (g p.2) ∂two =
      ∫⁻ q, Top q.1 q.2 ∂((wiener.map g).prod (wiener.map g)) := by
    rw [Measure.map_prod_map _ _ hg hg, lintegral_map Top_measurable (hg.prodMap hg)]
    rfl
  rw [e (fast_measurable c), e hm, fast_law hc]

/-- The largest value of X(t) - t². -/
def M (p : Path × Path) : ℝ := X (Z p) p - (Z p)^2

theorem M_nonneg : ∀ᵐ p ∂two, 0 ≤ M p := by
  filter_upwards [Z_top] with p hp
  have := hp 0
  rw [X_zero] at this
  unfold M; linarith

theorem Top_eq : ∀ᵐ p ∂two,
    Top (fun t => later 0 t p.1) (fun t => later 0 t p.2) = ENNReal.ofReal (M p) := by
  filter_upwards [Z_top] with p hp
  exact le_antisymm (iSup_le fun q => ENNReal.ofReal_le_ofReal (hp q))
    (le_sup_rat (F := fun t => X t p - t^2) ((X_cont p).sub (by fun_prop)) (Z p))

theorem M_aemeasurable : AEMeasurable M two := by
  have hm : Measurable fun (W : Path) t => later 0 t W := measurable_pi_iff.2 later_measurable
  refine ⟨fun p => (Top (fun t => later 0 t p.1) (fun t => later 0 t p.2)).toReal,
    (Top_measurable.comp (hm.prodMap hm)).ennreal_toReal, ?_⟩
  filter_upwards [Top_eq, M_nonneg] with p h1 h2
  rw [h1, ENNReal.toReal_ofReal h2]

theorem Zsq_int : Integrable (fun p => Z p^2) two := Z_spec.1.integrable_sq

/-- Scaling. -/
theorem scale_le (hM : Integrable M two) {s : ℝ} (hs : 0 < s) :
    s * (∫ p, X (Z p) p ∂two) - s^4 * (∫ p, Z p^2 ∂two) ≤ ∫ p, M p ∂two := by
  have hX : Integrable (fun p => X (Z p) p) two := by
    refine (hM.add Zsq_int).congr (ae_of_all _ fun p => ?_)
    simp [M]
  let c : ℝ≥0 := ⟨(s⁻¹)^2, by positivity⟩
  have hc : c ≠ 0 := by
    intro h; have : (s⁻¹)^2 = 0 := congrArg NNReal.toReal h
    exact (by positivity : (s⁻¹)^2 ≠ 0) this
  have hr : (√(c:ℝ))⁻¹ = s := by
    change (√((s⁻¹)^2))⁻¹ = s
    rw [Real.sqrt_sq (by positivity), inv_inv]
  have hi : Integrable (fun p => s * X (Z p) p - s^4 * Z p^2) two :=
    (hX.const_mul s).sub (Zsq_int.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hX.const_mul s) (Zsq_int.const_mul _)]
  have h1 : ∫⁻ p, ENNReal.ofReal (s * X (Z p) p - s^4 * Z p^2) ∂two ≤ ENNReal.ofReal (∫ p, M p ∂two) := by
    rw [ofReal_integral_eq_lintegral_ofReal hM M_nonneg, ← lintegral_congr_ae Top_eq, ← Top_scale hc]
    refine lintegral_mono fun p => ?_
    let F : ℝ → ℝ := fun t => fast c p.1 t.toNNReal + fast c p.2 (-t).toNNReal - t^2
    have hF : Continuous F := by
      have a (W : Path) : Continuous (fast c W) :=
        continuous_const.mul ((later_cont 0 W).comp (continuous_const.mul continuous_id))
      exact (((a _).comp continuous_real_toNNReal).add
        ((a _).comp (continuous_real_toNNReal.comp continuous_neg))).sub (by fun_prop)
    refine le_trans (le_of_eq ?_) (le_sup_rat hF (s^2 * Z p))
    congr 1
    have e (z : ℝ) : c * (s^2*z).toNNReal = z.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal', Real.coe_toNNReal']
      change (s⁻¹)^2 * _ = _
      rw [mul_max_of_nonneg _ _ (by positivity)]
      congr 1
      · field_simp
      · simp
    simp only [F, fast, hr, ← mul_neg, e, X]
    ring
  have h2 : ∫ p, (s * X (Z p) p - s^4 * Z p^2) ∂two ≤
      (∫⁻ p, ENNReal.ofReal (s * X (Z p) p - s^4 * Z p^2) ∂two).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ p, ENNReal.ofReal (-(s * X (Z p) p - s^4 * Z p^2)) ∂two)]
  refine h2.trans (ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae M_nonneg) h1)

/-- **The value of the path at the maximum point is four times the parabola, in mean.** -/
theorem four (hM : Integrable M two) :
    ∫ p, X (Z p) p ∂two = 4 * ∫ p, Z p^2 ∂two := by
  have hX : Integrable (fun p => X (Z p) p) two := by
    refine (hM.add Zsq_int).congr (ae_of_all _ fun p => ?_)
    simp [M]
  set x := ∫ p, X (Z p) p ∂two
  set v := ∫ p, Z p^2 ∂two
  have hMe : ∫ p, M p ∂two = x - v := integral_sub hX Zsq_int
  have hd : HasDerivAt (fun s : ℝ => s*x - s^4*v) (1*x - (4*1^3)*v) 1 := by
    have h := ((hasDerivAt_id' (1:ℝ)).mul_const x).fun_sub ((hasDerivAt_pow 4 (1:ℝ)).mul_const v)
    exact h.congr_deriv (by norm_num)
  have hl : IsLocalMax (fun s : ℝ => s*x - s^4*v) 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    have := scale_le hM hs
    rw [hMe] at this
    linarith
  linarith [hl.hasDerivAt_eq_zero hd]

/-- E max(X(t) - t²) = 3 E Z². -/
theorem mean_max (hM : Integrable M two) : ∫ p, M p ∂two = 3 * ∫ p, Z p^2 ∂two := by
  have hX : Integrable (fun p => X (Z p) p) two := by
    refine (hM.add Zsq_int).congr (ae_of_all _ fun p => ?_)
    simp [M]
  have : ∫ p, M p ∂two = (∫ p, X (Z p) p ∂two) - ∫ p, Z p^2 ∂two := integral_sub hX Zsq_int
  rw [this, four hM]; ring

end OracleCount.TautRange
