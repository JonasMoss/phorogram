import TautRange.Upper
import PriceLimit.Hat

/-! # The lower bound

The maximum is at least the larger of the two one-sided maxima over [0,a], minus a². By the
reflection principle these are distributed as √a|x| and √a|y| with x, y independent and standard
normal, and max(|x|,|y|) = (|x+y| + |x-y|)/2 has mean 2/√π. -/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

/-- The largest value of the path on [0,a]. -/
def S (a : ℝ≥0) (W : Path) : ℝ := processRunningMax (later 0) a W

theorem S_measurable (a : ℝ≥0) : Measurable (S a) :=
  (OracleCount.Penalised.Extreme.Fast.ScanReflection.adapted_max
    ((later_brownian 0).isFilteredPreBrownianReal_natural
      fun t => (later_measurable t).stronglyMeasurable) (later_cont 0) a).mono
    (Filtration.le _ _) le_rfl

theorem S_nonneg (a : ℝ≥0) (W : Path) : 0 ≤ S a W := by
  have := le_processRunningMax_of_mem_Icc (later_cont 0 W) (t := 0) (T := a) ⟨le_rfl, zero_le⟩
  rwa [later_zero] at this

theorem S_law {a : ℝ≥0} (ha : 0 < a) :
    wiener.map (S a) = γ.map fun x => √(a:ℝ) * |x| := by
  have hm : Measurable fun x : ℝ => √(a:ℝ) * |x| := by fun_prop
  have i1 : IsProbabilityMeasure (wiener.map (S a)) :=
    (Measure.isProbabilityMeasure_map_iff (S_measurable a).aemeasurable).2 inferInstance
  refine Measure.ext_of_Ici _ _ fun u => ?_
  rw [Measure.map_apply (S_measurable a) measurableSet_Ici, Measure.map_apply hm measurableSet_Ici]
  rcases le_total 0 u with hu | hu
  · have := later_max 0 ha hu
    rwa [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)] at this
  · rw [show S a ⁻¹' Ici u = univ from eq_univ_of_forall fun W => hu.trans (S_nonneg a W),
      show (fun x : ℝ => √(a:ℝ) * |x|) ⁻¹' Ici u = univ from
        eq_univ_of_forall fun x => hu.trans (by positivity), measure_univ, measure_univ]

theorem max_abs (x y : ℝ) : max |x| |y| = (|x+y| + |x-y|)/2 := by
  rcases abs_cases x with h1 | h1 <;> rcases abs_cases y with h2 | h2 <;>
    rcases abs_cases (x+y) with h3 | h3 <;> rcases abs_cases (x-y) with h4 | h4 <;>
    rcases max_cases |x| |y| with h5 | h5 <;> linarith

theorem abs_int : Integrable (fun x : ℝ => |x|) γ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

theorem gauss_two : gaussianReal 0 2 = γ.map fun x => √2 * x := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt (by norm_num)).symm

theorem abs_two : ∫ x, |x| ∂gaussianReal 0 2 = √2 * (2*(√(2*Real.pi))⁻¹) := by
  rw [gauss_two, integral_map (by fun_prop) (by fun_prop), ← PriceLimit.abs_mean,
    ← integral_const_mul]
  congr 1; funext x
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem sum_law : (γ.prod γ).map (fun p : ℝ × ℝ => p.1 + p.2) = gaussianReal 0 2 := by
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
  rw [Measure.conv] at this
  rw [this]; norm_num

theorem diff_law : (γ.prod γ).map (fun p : ℝ × ℝ => p.1 - p.2) = gaussianReal 0 2 := by
  have hn : γ.map (fun x : ℝ => -x) = γ := by
    rw [gaussianReal_map_neg, neg_zero]
  have h : (γ.prod γ).map (Prod.map id fun x : ℝ => -x) = γ.prod γ := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, hn]
  rw [← sum_law]
  conv_rhs => rw [← h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem max_mean : ∫ p : ℝ × ℝ, max |p.1| |p.2| ∂γ.prod γ = 2/√Real.pi := by
  have i1 : Integrable (fun p : ℝ × ℝ => |p.1+p.2|) (γ.prod γ) :=
    ((((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).comp_fst γ).add
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).comp_snd γ)).abs
  have i2 : Integrable (fun p : ℝ × ℝ => |p.1-p.2|) (γ.prod γ) :=
    ((((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).comp_fst γ).sub
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).comp_snd γ)).abs
  have e1 : ∫ p : ℝ × ℝ, |p.1+p.2| ∂γ.prod γ = ∫ x, |x| ∂gaussianReal 0 2 := by
    rw [← sum_law, integral_map (by fun_prop) (by fun_prop)]
  have e2 : ∫ p : ℝ × ℝ, |p.1-p.2| ∂γ.prod γ = ∫ x, |x| ∂gaussianReal 0 2 := by
    rw [← diff_law, integral_map (by fun_prop) (by fun_prop)]
  simp only [max_abs]
  rw [integral_div, integral_add i1 i2, e1, e2, abs_two, Real.sqrt_mul (by norm_num)]
  have : √2 ≠ 0 := by positivity
  have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp; norm_num

theorem S_mean {a : ℝ≥0} (ha : 0 < a) :
    Integrable (fun p : Path × Path => max (S a p.1) (S a p.2)) two ∧
    ∫ p, max (S a p.1) (S a p.2) ∂two = √(a:ℝ) * (2/√Real.pi) := by
  have hm : Measurable fun x : ℝ => √(a:ℝ) * |x| := by fun_prop
  have h1 : two.map (Prod.map (S a) (S a)) =
      (γ.prod γ).map (Prod.map (fun x => √(a:ℝ) * |x|) fun x => √(a:ℝ) * |x|) := by
    rw [← Measure.map_prod_map _ _ (S_measurable a) (S_measurable a),
      ← Measure.map_prod_map _ _ hm hm, S_law ha]
  have hS : Measurable (Prod.map (S a) (S a)) := (S_measurable a).prodMap (S_measurable a)
  have hc : Continuous fun q : ℝ × ℝ => max q.1 q.2 := by fun_prop
  have e (p : ℝ × ℝ) : max (√(a:ℝ) * |p.1|) (√(a:ℝ) * |p.2|) = √(a:ℝ) * max |p.1| |p.2| :=
    (mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)).symm
  have hi : Integrable (fun p : ℝ × ℝ => max |p.1| |p.2|) (γ.prod γ) :=
    (abs_int.comp_fst γ).sup (abs_int.comp_snd γ)
  constructor
  · have h2 : Integrable (fun q : ℝ × ℝ => max q.1 q.2) (two.map (Prod.map (S a) (S a))) := by
      rw [h1, integrable_map_measure hc.aestronglyMeasurable (hm.prodMap hm).aemeasurable]
      refine (hi.const_mul √(a:ℝ)).congr (ae_of_all _ fun p => ?_)
      exact (e p).symm
    exact (integrable_map_measure hc.aestronglyMeasurable hS.aemeasurable).1 h2
  · have h2 := integral_map (μ := two) hS.aemeasurable (f := fun q : ℝ × ℝ => max q.1 q.2)
      hc.aestronglyMeasurable
    simp only [Prod.map] at h2
    rw [← h2]
    change ∫ q : ℝ × ℝ, max q.1 q.2 ∂two.map (Prod.map (S a) (S a)) = _
    rw [h1, integral_map (hm.prodMap hm).aemeasurable hc.aestronglyMeasurable]
    simp only [Prod.map, e]
    rw [integral_const_mul, max_mean]

theorem S_le (a : ℝ≥0) : ∀ᵐ p ∂two, max (S a p.1) (S a p.2) - (a:ℝ)^2 ≤ M p := by
  filter_upwards [Z_top] with p hp
  have key {t : ℝ} (ht : |t| ≤ a) : X t p ≤ M p + (a:ℝ)^2 := by
    have h1 := hp t
    have h2 : t^2 ≤ (a:ℝ)^2 := sq_le_sq.2 (by rwa [abs_of_nonneg a.coe_nonneg])
    unfold M; linarith
  rw [sub_le_iff_le_add]
  refine max_le ?_ ?_
  · obtain ⟨t, ht, e⟩ := exists_mem_Icc_eq_processRunningMax (later_cont 0 p.1) a
    unfold S; rw [← e]
    have h := key (t := t) (by rw [abs_of_nonneg t.coe_nonneg]; exact ht.2)
    rwa [X_right t.coe_nonneg, Real.toNNReal_coe] at h
  · obtain ⟨t, ht, e⟩ := exists_mem_Icc_eq_processRunningMax (later_cont 0 p.2) a
    unfold S; rw [← e]
    have h := key (t := -t) (by rw [abs_neg, abs_of_nonneg t.coe_nonneg]; exact ht.2)
    rwa [X_left (neg_nonpos.2 t.coe_nonneg), neg_neg, Real.toNNReal_coe] at h

/-- If 4π a³ = 1 then a² ≤ E Z². -/
theorem var_ge {a : ℝ} (ha : 0 < a) (h3 : 4*Real.pi*a^3 = 1) : a^2 ≤ ∫ p, Z p^2 ∂two := by
  let c : ℝ≥0 := ⟨a, ha.le⟩
  obtain ⟨h1, h2⟩ := S_mean (a := c) ha
  have h4 := integral_mono_ae (h1.sub (integrable_const (a^2))) M_int (S_le c)
  simp only [Pi.sub_apply] at h4
  rw [integral_sub h1 (integrable_const _), h2, mean_max M_int, integral_const, probReal_univ,
    one_smul] at h4
  have hp := Real.pi_pos
  have h5 : √a * (2/√Real.pi) = 4*a^2 := by
    have h6 : √a = 2*a^2*√Real.pi := by
      rw [Real.sqrt_eq_iff_mul_self_eq ha.le (by positivity)]
      symm
      have := Real.mul_self_sqrt hp.le
      calc 2*a^2*√Real.pi*(2*a^2*√Real.pi) = 4*a^4*(√Real.pi*√Real.pi) := by ring
        _ = a*(4*Real.pi*a^3) := by rw [this]; ring
        _ = a := by rw [h3, mul_one]
    rw [h6]
    have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp; norm_num
  change √a * (2/√Real.pi) - a^2 ≤ _ at h4
  rw [h5] at h4
  linarith

end OracleCount.TautRange
