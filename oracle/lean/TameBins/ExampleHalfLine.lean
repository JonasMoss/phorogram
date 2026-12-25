module

public import TameBins.ExampleSmooth
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exponential density, and a density with a pole
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {x r : ℝ}

/-! ## Example 3: the exponential density -/

theorem exponential_of_nonneg (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  simp [exponentialPDFReal, gammaPDFReal, hx]

theorem exponential_of_neg (hx : x < 0) : exponentialPDFReal r x = 0 := by
  simp [exponentialPDFReal, gammaPDFReal, not_le.2 hx]

theorem exp_deriv (r c x : ℝ) :
    HasDerivAt (fun x => c * Real.exp (-(r * x))) (-r * c * Real.exp (-(r * x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(r * x)) (-(r * 1)) x := ((hasDerivAt_id x).const_mul r).neg
  exact (h1.exp.const_mul c).congr_deriv (by ring)

/-- **Example 3.** Every exponential density is in the class. -/
theorem exponential_inClass (hr : 0 < r) : Shape (exponentialPDFReal r) ∧
    LogShape (exponentialPDFReal r) ∧ GapEnds (exponentialPDFReal r) ∧
      IsDomain (exponentialPDFReal r) (Ici 0) := by
  have hf : Density (exponentialPDFReal r) := density_of_lintegral (measurable_exponentialPDFReal r)
    (exponentialPDFReal_nonneg hr) (lintegral_exponentialPDF_eq_one hr)
  have eqOn : EqOn (exponentialPDFReal r) (fun x => r * Real.exp (-(r * x))) (Ioi 0) :=
    fun x hx => exponential_of_nonneg (le_of_lt hx)
  have hd := deriv_eq_of_eqOn isOpen_Ioi eqOn fun y _ => exp_deriv r r y
  have hneg : ∀ᶠ x : ℝ in 𝓝[<] 0, exponentialPDFReal r x = 0 :=
    eventually_nhdsWithin_of_forall fun x hx => exponential_of_neg hx
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, exponentialPDFReal r x = r * Real.exp (-(r * x)) :=
    eventually_nhdsWithin_of_forall fun x hx => eqOn hx
  suffices key : Shape (exponentialPDFReal r) ∧ LogShape (exponentialPDFReal r) ∧
      GapEnds (exponentialPDFReal r) from ⟨key.1, key.2.1, key.2.2, isClosed_Ici, ordConnected_Ici,
        fun x hx => exponential_of_neg (not_le.1 hx)⟩
  refine inClass hf {0} (fun x hx => ?_) ?_
    (.of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => exponential_of_neg hx)) (by
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨.of_eq (Or.inl rfl) hpos (by fun_prop) (by simpa using hr),
        .of_const (Or.inr rfl) hneg⟩)
  · rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hx) with h | h
    · exact Or.inl ⟨0, (eventually_lt_nhds h).mono fun y hy => exponential_of_neg hy⟩
    · refine Or.inr (.of_eqOn isOpen_Ioi h eqOn (fun y _ => exp_deriv r r y)
        (fun y _ => exp_deriv r _ y) (by fun_prop) (by positivity) ?_ ?_)
      · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hr.ne') hr.ne') (Real.exp_pos _).ne'
      · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hr.ne')
          (mul_ne_zero (neg_ne_zero.2 hr.ne') hr.ne')) (Real.exp_pos _).ne'
  · refine .of_top (Or.inl ⟨Or.inl rfl, rfl⟩) ?_ ?_
    · refine (tendsto_id.atTop_mul_const hr).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have := Real.exp_pos (-(r * x))
      simp only [order, id]
      rw [hd hx, eqOn hx, abs_of_pos hx, abs_mul, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos this]
      field_simp
    · refine integrableAt_of_decay (C := 6 / r) (Or.inl rfl) ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h4 := Real.pow_div_factorial_le_exp (r * x) (by positivity) 3
      have e : |x| ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
        rw [abs_of_pos hx, Real.rpow_neg hx.le]; norm_cast
      have := Real.exp_pos (-(r * x))
      rw [hd hx, abs_mul, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos this, e, Real.exp_neg]
      calc r * r * (Real.exp (r * x))⁻¹ ≤ r * r * ((r * x) ^ 3 / Nat.factorial 3)⁻¹ := by gcongr
        _ = 6 / r * (x ^ 3)⁻¹ := by norm_num [Nat.factorial]; field_simp

/-! ## Example 5: a pole -/

/-- The density `1/(2√x)` on (0,1]. -/
def rootPole : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun x => 1 / (2 * √x)

theorem rootPole_eq (h : x ∈ Ioc (0 : ℝ) 1) : rootPole x = 1 / 2 * x ^ (-(1 / 2) : ℝ) := by
  rw [rootPole, indicator_of_mem h, Real.sqrt_eq_rpow, Real.rpow_neg h.1.le]
  field_simp

theorem rootPole_out (h : x ∉ Ioc (0 : ℝ) 1) : rootPole x = 0 := indicator_of_notMem h _

theorem rootPole_density : Density rootPole := by
  have h1 : IntervalIntegrable (fun x : ℝ => 1 / 2 * x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have e : rootPole = (Ioc (0 : ℝ) 1).indicator fun x => 1 / 2 * x ^ (-(1 / 2) : ℝ) := by
    ext x
    by_cases h : x ∈ Ioc (0 : ℝ) 1
    · rw [rootPole_eq h, indicator_of_mem h]
    · rw [rootPole_out h, indicator_of_notMem h]
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Ioc,
    indicator_nonneg fun x _ => by positivity, ?_, ?_⟩
  · rw [e, integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1
  · rw [e, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num

theorem rpow_deriv (c p : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => c * x ^ p) (c * p * x ^ (p - 1)) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul c).congr_deriv (by ring)

/-- **Example 5.** The density `1/(2√x)` on (0,1] is in the class. The order at the pole is 1/2. -/
theorem rootPole_inClass : Shape rootPole ∧ LogShape rootPole ∧ GapEnds rootPole ∧
    IsDomain rootPole (Icc 0 1) := by
  have eqOn : EqOn rootPole (fun x => 1 / 2 * x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    fun x hx => rootPole_eq (Ioo_subset_Ioc_self hx)
  have hd := deriv_eq_of_eqOn isOpen_Ioo eqOn fun y hy => rpow_deriv _ _ hy.1
  have near : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have pole : GoodEnd rootPole (𝓝[>] 0) fun x => |x - 0| := by
    refine .of_order (L := 1 / 2) (Or.inr ⟨0, Or.inl rfl, rfl⟩) (by norm_num) ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [near] with x hx
      have h0 := hx.1
      simp only [order]
      rw [hd hx, eqOn hx, sub_zero, abs_of_pos h0, abs_mul,
        abs_of_pos (by positivity : 0 < x ^ (-(1 / 2) - 1 : ℝ)), Real.rpow_sub_one h0.ne']
      norm_num
      field_simp
      norm_num
    · refine ⟨Ioo 0 1, near, ?_⟩
      have h1 : IntegrableOn (fun x : ℝ => 1 / 2 * x ^ (-(3 / 4) : ℝ)) (Ioo 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)).const_mul _
      refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioo
      have h0 := hx.1
      simp only
      rw [hd hx, abs_mul, abs_of_pos (by positivity : 0 < x ^ (-(1 / 2) - 1 : ℝ)),
        Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow (x ^ _), ← Real.rpow_mul h0.le,
        show |(1 / 2 : ℝ) * -(1 / 2)| = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  suffices key : Shape rootPole ∧ LogShape rootPole ∧ GapEnds rootPole from ⟨key.1, key.2.1,
    key.2.2, isDomain_indicator isClosed_Icc ordConnected_Icc Ioc_subset_Icc_self⟩
  refine inClass rootPole_density {0, 1} (fun x hx => ?_)
    (.of_zero (Or.inl rfl) ((eventually_gt_atTop 1).mono
      fun x hx => rootPole_out fun h => hx.not_ge h.2))
    (.of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono
      fun x hx => rootPole_out fun h => hx.not_gt h.1))
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨⟨pole, .of_const (c := 0) (Or.inr rfl) (eventually_nhdsWithin_of_forall
        fun x (hx : x < 0) => rootPole_out fun h => hx.not_gt h.1)⟩, .of_const (c := 0) (Or.inl rfl)
        (eventually_nhdsWithin_of_forall fun x (hx : 1 < x) => rootPole_out fun h => hx.not_ge h.2),
        .of_eq (Or.inr rfl) ?_ (g := fun x => 1 / 2 * x ^ (-(1 / 2) : ℝ)) ?_ (by simp)⟩
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using eqOn hx
      · exact contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl one_ne_zero)))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact Or.inl ⟨0, (eventually_lt_nhds h).mono fun y hy => rootPole_out fun h => hy.not_gt h.1⟩
    rcases lt_or_gt_of_ne hx.2 with h' | h'
    · refine Or.inr (.of_eqOn isOpen_Ioo ⟨h, h'⟩ eqOn (fun y hy => rpow_deriv _ _ hy.1)
        (fun y hy => rpow_deriv _ _ hy.1)
        (contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl h.ne'))) (by positivity) ?_ ?_)
      · exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos h _).ne'
      · exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos h _).ne'
    · exact Or.inl ⟨0, (eventually_gt_nhds h').mono fun y hy => rootPole_out fun h => hy.not_ge h.2⟩

end TameBins
