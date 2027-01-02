import TautRange.Scale
import BrownianRange.Drift

/-! # The upper bound

X(Z) - 2b|Z| is at most the larger of two independent maxima of Brownian motion with drift -2b,
so its mean is at most 3/(8b). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

variable {a b : ℝ}

theorem int_sub {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- The path reaches the line a + 2bt. -/
def Hit (a b : ℝ) : Set Path := {W | ∃ s : ℝ≥0, a ≤ later 0 s W - 2*b*s}

theorem hit_prob (hb : 0 < b) (ha : 0 ≤ a) :
    wiener (Hit a b) ≤ ENNReal.ofReal (Real.exp (-(4*b*a))) := by
  have := BrownianRange.line_tail (later_brownian 0).toIsPreBrownianReal later_measurable
    (later_cont 0) later_zero (show 0 < 2*b by positivity) ha
  refine this.trans (le_of_eq ?_)
  congr 3; ring

theorem two_hit (hb : 0 < b) (ha : 0 ≤ a) :
    two {p | p.1 ∈ Hit a b ∨ p.2 ∈ Hit a b} ≤
      ENNReal.ofReal (2*Real.exp (-(4*b*a)) - Real.exp (-(8*b*a))) := by
  let T := toMeasurable wiener (Hit a b)
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set q := Real.exp (-(4*b*a)) with hq
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hp : wiener.real T ≤ q := by
    rw [Measure.real, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hit_prob hb ha)
  have h1 : {p : Path × Path | p.1 ∈ Hit a b ∨ p.2 ∈ Hit a b} ⊆ (Tᶜ ×ˢ Tᶜ)ᶜ := by
    rintro p (h | h) ⟨h2, h3⟩
    · exact h2 (subset_toMeasurable _ _ h)
    · exact h3 (subset_toMeasurable _ _ h)
  refine (measure_mono h1).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [probReal_compl_eq_one_sub (hT.compl.prod hT.compl), measureReal_prod_prod,
    probReal_compl_eq_one_sub hT]
  have h2 : Real.exp (-(8*b*a)) = q*q := by rw [hq, ← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 : 0 ≤ wiener.real T := measureReal_nonneg
  nlinarith

theorem tail_int (hb : 0 < b) : ∫⁻ a in Ioi (0:ℝ),
    ENNReal.ofReal (2*Real.exp (-(4*b*a)) - Real.exp (-(8*b*a))) = ENNReal.ofReal (3/(8*b)) := by
  have i (c : ℝ) (hc : 0 < c) : IntegrableOn (fun a => Real.exp (-(c*a))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0
  have e (c : ℝ) (hc : 0 < c) : ∫ a in Ioi (0:ℝ), Real.exp (-(c*a)) = 1/c := by
    have := integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at this
    rw [this]; field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal
    (int_sub ((i (4*b) (by positivity)).const_mul 2) (i (8*b) (by positivity)))]
  · congr 1
    rw [integral_sub ((i (4*b) (by positivity)).const_mul 2) (i (8*b) (by positivity)),
      integral_const_mul, e _ (by positivity), e _ (by positivity)]
    field_simp; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha : 0 < a := ha
    have : Real.exp (-(8*b*a)) ≤ Real.exp (-(4*b*a)) := Real.exp_le_exp.2 (by nlinarith [mul_pos hb ha])
    have := Real.exp_pos (-(4*b*a))
    simp only [Pi.zero_apply]; linarith

theorem Xb_aemeasurable (b : ℝ) : AEMeasurable (fun p => X (Z p) p - 2*b*|Z p|) two := by
  have hZ := Z_spec.1.aemeasurable
  have h : AEMeasurable (fun p => M p + Z p^2 - 2*b*|Z p|) two :=
    (M_aemeasurable.add (hZ.pow_const 2)).sub ((continuous_abs.measurable.comp_aemeasurable hZ).const_mul _)
  refine h.congr (ae_of_all _ fun p => ?_)
  simp [M]

theorem pos_part (hb : 0 < b) :
    ∫⁻ p, ENNReal.ofReal (X (Z p) p - 2*b*|Z p|) ∂two ≤ ENNReal.ofReal (3/(8*b)) := by
  have h0 : (fun p => ENNReal.ofReal (X (Z p) p - 2*b*|Z p|)) =
      fun p => ENNReal.ofReal (max (X (Z p) p - 2*b*|Z p|) 0) := by
    funext p; exact (ofReal_max_zero _).symm
  rw [h0, lintegral_eq_lintegral_meas_le two
    (f := fun p => max (X (Z p) p - 2*b*|Z p|) 0) (ae_of_all _ fun p => le_max_right _ _)
    ((Xb_aemeasurable b).max aemeasurable_const), ← tail_int hb]
  refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
  have ha : 0 < a := ha
  refine (measure_mono fun p hp => ?_).trans (two_hit hb ha.le)
  have hp : a ≤ max (X (Z p) p - 2*b*|Z p|) 0 := hp
  have h1 : a ≤ X (Z p) p - 2*b*|Z p| := (le_max_iff.1 hp).resolve_right (not_le.2 ha)
  rcases le_total 0 (Z p) with h | h
  · refine .inl ⟨(Z p).toNNReal, ?_⟩
    rw [← X_right h, Real.coe_toNNReal _ h]
    rwa [abs_of_nonneg h] at h1
  · refine .inr ⟨(-Z p).toNNReal, ?_⟩
    rw [← X_left h, Real.coe_toNNReal _ (neg_nonneg.2 h)]
    rwa [abs_of_nonpos h] at h1

theorem absZ_int : Integrable (fun p => |Z p|) two := (Z_spec.1.integrable one_le_two).abs

theorem M_int : Integrable M two := by
  have h1 : Integrable (fun p => max (X (Z p) p - 2*1*|Z p|) 0) two := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((Xb_aemeasurable 1).max aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun p => le_max_right _ _)).1 ?_
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) (pos_part one_pos))
    exact lintegral_congr fun p => ofReal_max_zero _
  refine (h1.add (absZ_int.const_mul 2)).mono' M_aemeasurable.aestronglyMeasurable ?_
  filter_upwards [M_nonneg] with p hp
  rw [Real.norm_of_nonneg hp]
  have := le_max_left (X (Z p) p - 2*1*|Z p|) 0
  simp only [Pi.add_apply]
  unfold M
  nlinarith [sq_nonneg (Z p)]

/-- 4 E Z² ≤ 2b E|Z| + 3/(8b). -/
theorem drift_bound (hb : 0 < b) :
    4 * ∫ p, Z p^2 ∂two ≤ 2*b*(∫ p, |Z p| ∂two) + 3/(8*b) := by
  have hX : Integrable (fun p => X (Z p) p) two := by
    refine (M_int.add Zsq_int).congr (ae_of_all _ fun p => ?_)
    simp [M]
  have hi := int_sub hX (absZ_int.const_mul (2*b))
  have h1 : ∫ p, (X (Z p) p - 2*b*|Z p|) ∂two ≤ 3/(8*b) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) (pos_part hb)
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ p, ENNReal.ofReal (-(X (Z p) p - 2*b*|Z p|)) ∂two)]
  rw [integral_sub hX (absZ_int.const_mul _), integral_const_mul, four M_int] at h1
  linarith

/-- E|Z| is strictly smaller than the root mean square, because |Z| is not constant. -/
theorem abs_lt_root {r : ℝ} (hr : 0 ≤ r) (h : ∫ p, Z p^2 ∂two = r^2) :
    2*r*(∫ p, |Z p| ∂two) < 2*r^2 := by
  have hi : Integrable (fun p => (|Z p| - r)^2) two := by
    refine ((Zsq_int.sub (absZ_int.const_mul (2*r))).add (integrable_const (r^2))).congr
      (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← sq_abs (Z p)]; ring
  have h1 : 0 < ∫ p, (|Z p| - r)^2 ∂two := by
    rw [integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _) hi]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h2 : ∀ᵐ p ∂two, (|Z p| - r)^2 = 0 := by
      rw [ae_iff]; exact h0
    have h3 : ∀ᵐ p ∂two, False := by
      filter_upwards [h2, Z_law r, Z_law (-r)] with p a1 a2 a3
      have : |Z p| = r := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 a1]
      rcases (abs_eq hr).1 this with h | h
      · exact a2 h
      · exact a3 h
    exact h3.exists.choose_spec
  have h2 : ∫ p, (|Z p| - r)^2 ∂two = r^2 - 2*r*(∫ p, |Z p| ∂two) + r^2 := by
    have e : (fun p => (|Z p| - r)^2) = fun p => (Z p^2 - 2*r*|Z p|) + r^2 := by
      funext p; rw [← sq_abs (Z p)]; ring
    rw [e, integral_add (int_sub Zsq_int (absZ_int.const_mul (2*r))) (integrable_const _),
      integral_sub Zsq_int (absZ_int.const_mul _), integral_const_mul, h, integral_const,
      probReal_univ, one_smul]
  linarith

/-- If 16 b³ = 3 then E Z² < b². -/
theorem var_lt (hb : 0 < b) (h3 : 16*b^3 = 3) : ∫ p, Z p^2 ∂two < b^2 := by
  have hv : 0 ≤ ∫ p, Z p^2 ∂two := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∫ p, Z p^2 ∂two = r^2 :=
    ⟨√(∫ p, Z p^2 ∂two), Real.sqrt_nonneg _, (Real.sq_sqrt hv).symm⟩
  have h1 := drift_bound hb
  have h2 := abs_lt_root hr h
  have h4 : 3/(8*b) = 2*b^2 := by field_simp; linarith
  have hr0 : 0 < r := by
    rcases hr.eq_or_lt with h5 | h5
    · subst h5; simp at h2
    · exact h5
  have h5 : ∫ p, |Z p| ∂two < r := by nlinarith
  rw [h, h4] at h1
  rw [h]
  have h6 : (2*r+b)*(r-b) < 0 := by nlinarith
  have h7 : r < b := by nlinarith
  nlinarith

end OracleCount.TautRange
