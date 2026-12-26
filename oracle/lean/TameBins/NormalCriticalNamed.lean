module

public import TameBins.NormalLimitAll
public import TameBins.NormalPlainNamed
import Mathlib.Tactic

/-!
# The normal limit for named densities with critical ends

`normalLimit` has no condition on the ends. So it also covers the densities that `logSq_critical`
leaves out of `normalLimit_plain`: the tail `1/(x log² x)` on `x > e`, which has no moment of any
positive order, and the pole `1/(x log² x)` on `(0, 1/e)` (`logPole`), for which no power `f^(1+r)`,
`r > 0`, is integrable. The variance is the same number `limitVar` as for the other densities
(`classicLimit_all`), since a limit law is unique.
`named_normalLimit_all` is one statement for the whole list.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ} {v w : ℝ≥0}

/-! ## One variance -/

/-- The variance is determined by one density. -/
theorem ClassicLimit.unique (h : ClassicLimit v f D) (h' : ClassicLimit w f D) : v = w := by
  have key (v : ℝ≥0) : ∫ z, z ^ 2 ∂gaussianReal 0 v = v := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at h1
    simpa using h1
  have sq : Continuous fun z : ℝ => z ^ 2 := by fun_prop
  have gr : ∃ C : ℝ, ∀ z : ℝ, |z ^ 2| ≤ C * (1 + ‖z‖ ^ 2) := ⟨1, fun z => by
    rw [abs_of_nonneg (sq_nonneg z), Real.norm_eq_abs, sq_abs]; linarith⟩
  have h1 := tendsto_nhds_unique (h.1.2 _ sq gr) (h'.1.2 _ sq gr)
  rw [key, key] at h1
  exact_mod_cast h1

/-- **The normal limit without flat intervals**, with the constant `limitVar`. -/
theorem classicLimit_all (hf : Shape f) (hD : IsDomain f D)
    (h0 : Flats f fun k : Fin 0 => k.elim0) : ClassicLimit limitVar f D := by
  obtain ⟨v, -, h⟩ := normalLimit_classic
  have h1 := normal_classicLimit 0 one_ne_zero (isDomain_univ (gaussianPDFReal 0 1))
  have h2 := h _ _ (normal_inClass 0 one_ne_zero).1 (isDomain_univ _)
    (normal_plain 0 one_ne_zero).2
  exact h1.unique h2 ▸ h f D hf hD h0

/-! ## Two critical tails -/

/-- A tail `g` on `[a, ∞)` that falls has no flat intervals. -/
theorem flats_of_tail {g : ℝ → ℝ} {a : ℝ} (h : ∀ x > a, deriv ((Ici a).indicator g) x ≠ 0) :
    Flats ((Ici a).indicator g) fun k : Fin 0 => k.elim0 := by
  refine flats_of_slope {a} (fun x hx => ?_) _
  rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hx) with h' | h'
  · exact .inr (indicator_of_notMem (not_le.2 h') _)
  · exact .inl (h x h')

theorem logSq_flats : Flats logSq fun k : Fin 0 => k.elim0 := by
  refine flats_of_tail fun x (hx : Real.exp 1 < x) => ?_
  have h0 : 0 < x := (Real.exp_pos 1).trans hx
  have h1 : 1 ≤ Real.log x := one_le_log hx.le
  have e : (Ici (Real.exp 1)).indicator (fun x => 1 / (x * Real.log x ^ 2)) =ᶠ[𝓝 x]
      fun x => 1 / (x * Real.log x ^ 2) :=
    (eventually_gt_nhds hx).mono fun y hy => indicator_of_mem (mem_Ici.2 hy.le) _
  have hd := ((hasDerivAt_id x).mul ((Real.hasDerivAt_log h0.ne').pow 2)).inv
    (by simp only [Pi.mul_apply, Pi.pow_apply, id]; positivity)
  have e2 : (fun x : ℝ => 1 / (x * Real.log x ^ 2)) = (id * Real.log ^ 2)⁻¹ := by
    ext y; simp
  rw [e.deriv_eq, e2, hd.deriv]
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  refine div_ne_zero (neg_ne_zero.2 (ne_of_gt ?_)) (by positivity)
  have : 0 < Real.log x := by linarith
  positivity

/-- **The tail `1/(x log² x)`** on `x > e`. Compare `logSq_critical`. -/
theorem logSq_classicLimit (hD : IsDomain logSq D) : ClassicLimit limitVar logSq D :=
  classicLimit_all logSq_inClass.1 hD logSq_flats

/-! ## A critical pole -/

/-- The density `1/(x log² x)` on `(0, 1/e)`. -/
def logPole : ℝ → ℝ := (Ioo 0 (Real.exp (-1))).indicator fun x => 1 / (x * Real.log x ^ 2)

theorem logPole_out (h : x ∉ Ioo 0 (Real.exp (-1))) : logPole x = 0 := indicator_of_notMem h _

theorem logPole_eqOn : EqOn logPole (fun x => 1 / (x * Real.log x ^ 2)) (Ioo 0 (Real.exp (-1))) :=
  fun _ hx => indicator_of_mem hx _

theorem log_lt_neg_one (hx : x ∈ Ioo 0 (Real.exp (-1))) : Real.log x < -1 :=
  (Real.log_lt_iff_lt_exp hx.1).2 hx.2

theorem logPole_density : Density logPole := by
  have hm : Measurable fun x : ℝ => 1 / (x * Real.log x ^ 2) := by fun_prop
  have h0 : (0 : ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hn : ∀ x ∈ Ioo 0 (Real.exp (-1)), 0 ≤ 1 / (x * Real.log x ^ 2) := fun x hx => by
    have := hx.1; positivity
  have hd : ∀ x ∈ Ioo 0 (Real.exp (-1)),
      HasDerivAt (fun x => -(Real.log x)⁻¹) (1 / (x * Real.log x ^ 2)) x := fun x hx => by
    have h1 := log_lt_neg_one hx
    have h2 := hx.1.ne'
    have h3 : Real.log x ≠ 0 := by linarith
    refine ((Real.hasDerivAt_log h2).inv h3).neg.congr_deriv ?_
    field_simp
  -- the primitive `-1/log x` is continuous at the pole
  have hc : ContinuousOn (fun x => -(Real.log x)⁻¹) (Icc 0 (Real.exp (-1))) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h1
    · have h2 : Tendsto (fun x => -(Real.log x)⁻¹) (𝓝[≠] 0) (𝓝 (-(Real.log 0)⁻¹)) := by
        have := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero).neg
        simpa using this
      exact (continuousAt_iff_punctured_nhds.2 h2).continuousWithinAt
    · have h2 : Real.log x ≤ -1 := (Real.log_le_iff_le_exp h1).2 hx.2
      exact ((Real.continuousAt_log h1.ne').inv₀ (by linarith)).neg.continuousWithinAt
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  refine ⟨hm.indicator measurableSet_Ioo, indicator_nonneg hn, ?_, ?_⟩
  · rw [logPole, integrable_indicator_iff measurableSet_Ioo]
    exact hi.mono_set Ioo_subset_Ioc_self
  · rw [logPole, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h0, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0
        hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2 hi)]
    simp

/-- The first derivative. -/
theorem logPole_d1 (hx : x ∈ Ioo 0 (Real.exp (-1))) :
    HasDerivAt (fun x => 1 / (x * Real.log x ^ 2))
      (-(Real.log x + 2) / (x ^ 2 * Real.log x ^ 3)) x := by
  have h1 := log_lt_neg_one hx
  have h2 := hx.1.ne'
  have h3 : Real.log x ≠ 0 := by linarith
  have h := ((hasDerivAt_id x).mul ((Real.hasDerivAt_log h2).pow 2)).inv
    (by simp only [Pi.mul_apply, Pi.pow_apply, id]; positivity)
  have e : (fun x : ℝ => 1 / (x * Real.log x ^ 2)) = (id * Real.log ^ 2)⁻¹ := by ext y; simp
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  norm_num
  field_simp

/-- The second derivative. It is positive. -/
theorem logPole_d2 (hx : x ∈ Ioo 0 (Real.exp (-1))) :
    HasDerivAt (fun x => -(Real.log x + 2) / (x ^ 2 * Real.log x ^ 3))
      (2 * (Real.log x ^ 2 + 3 * Real.log x + 3) / (x ^ 3 * Real.log x ^ 4)) x := by
  have h1 := log_lt_neg_one hx
  have h2 := hx.1.ne'
  have h3 : Real.log x ≠ 0 := by linarith
  have hl := Real.hasDerivAt_log h2
  have h := (hl.add_const 2).neg.div ((hasDerivAt_pow 2 x).mul (hl.pow 3))
    (by simp only [Pi.mul_apply, Pi.pow_apply]; positivity)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  norm_num
  field_simp
  ring

theorem logPole_near : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (Real.exp (-1)) ∧ Real.log x < -3 := by
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1)),
    Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-3)] with x a b using ⟨a, b⟩

/-- The order next to the pole. -/
theorem logPole_order : ∀ᶠ x in 𝓝[>] (0 : ℝ),
    order logPole (fun x => |x - 0|) x = 1 + 2 * (Real.log x)⁻¹ := by
  filter_upwards [logPole_near] with x ⟨hx, h1⟩
  have h0 := hx.1
  have h3 : Real.log x ≠ 0 := by linarith
  have h4 : 0 < -(Real.log x + 2) / (x ^ 2 * -Real.log x ^ 3) := by
    have : 0 < -Real.log x ^ 3 := by
      have : 0 < (-Real.log x) ^ 3 := pow_pos (by linarith) 3
      nlinarith
    exact div_pos (by linarith) (by positivity)
  have h5 : |-(Real.log x + 2) / (x ^ 2 * Real.log x ^ 3)| =
      -(Real.log x + 2) / (x ^ 2 * -Real.log x ^ 3) := by
    rw [← abs_neg, ← div_neg, ← mul_neg, abs_of_pos h4]
  rw [order, deriv_eq_of_eqOn isOpen_Ioo logPole_eqOn (fun y hy => logPole_d1 hy) hx,
    logPole_eqOn hx, h5, sub_zero, abs_of_pos h0]
  field_simp

theorem logPole_order_lim : Tendsto (order logPole fun x => |x - 0|) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).const_mul 2).const_add 1
  rw [mul_zero, add_zero] at h
  exact h.congr' (logPole_order.mono fun x hx => hx.symm)

theorem logPole_goodEnd : GoodEnd logPole (𝓝[>] 0) fun x => |x - 0| := by
  have hl : 𝓝[>] (0 : ℝ) = 𝓝[>] 0 ∨ 𝓝[>] (0 : ℝ) = 𝓝[<] 0 := .inl rfl
  have hψ : ∀ᶠ x in 𝓝[>] (0 : ℝ), |x - 0| * logPole x = (Real.log x ^ 2)⁻¹ := by
    filter_upwards [logPole_near] with x ⟨hx, h1⟩
    have h0 := hx.1
    rw [logPole_eqOn hx, sub_zero, abs_of_pos h0]
    field_simp
  have d1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (fun y => |y - 0| * logPole y) x =
      -2 / (x * Real.log x ^ 3) := by
    filter_upwards [spread hl hψ, logPole_near] with x a ⟨hx, h1⟩
    have h2 := hx.1.ne'
    have h3 : Real.log x ≠ 0 := by linarith
    have e1 : (fun y => |y - 0| * logPole y) =ᶠ[𝓝 x] (Real.log ^ 2)⁻¹ := a
    rw [e1.deriv_eq, (((Real.hasDerivAt_log h2).pow 2).inv (pow_ne_zero 2 h3)).deriv]
    simp only [Pi.pow_apply]
    norm_num
    field_simp
  have d2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (deriv fun y => |y - 0| * logPole y) x =
      2 * (Real.log x + 3) / (x ^ 2 * Real.log x ^ 4) := by
    filter_upwards [spread hl d1, logPole_near] with x a ⟨hx, h1⟩
    have h2 := hx.1.ne'
    have h3 : Real.log x ≠ 0 := by linarith
    have e1 : (deriv fun y => |y - 0| * logPole y) =ᶠ[𝓝 x] fun y => -2 / (y * Real.log y ^ 3) := a
    have e2 := (hasDerivAt_const x (-2 : ℝ)).div ((hasDerivAt_id x).mul
      ((Real.hasDerivAt_log h2).pow 3)) (by simp only [Pi.mul_apply, Pi.pow_apply, id]; positivity)
    rw [e1.deriv_eq]
    refine e2.deriv.trans ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    norm_num
    field_simp
  refine ⟨⟨_, (continuous_coe_real_ereal.tendsto 1).comp logPole_order_lim⟩,
    ⟨((-2 : ℝ) : EReal), tendsto_const_nhds.congr' ?_⟩, .inr ⟨?_, .inr ?_, ?_⟩⟩
  · filter_upwards [logPole_order, logPole_near] with x h ⟨hx, h1⟩
    have h3 : Real.log x ≠ 0 := by linarith
    rw [h, sub_zero, abs_of_pos hx.1, abs_of_neg (by linarith : Real.log x < 0)]
    congr 1
    field_simp
    ring
  · filter_upwards [logPole_near] with x ⟨hx, h1⟩
    have h3 : Real.log x ≠ 0 := by linarith
    have h0 := hx.1
    refine AnalyticAt.congr (f := fun x => 1 / (x * Real.log x ^ 2)) ?_
      (logPole_eqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).symm
    exact analyticAt_const.div (analyticAt_id.mul ((analyticAt_log h0).pow 2))
      (by positivity)
  · filter_upwards [d2, logPole_near] with x a ⟨hx, h1⟩
    rw [a]
    have h3 : Real.log x ≠ 0 := by linarith
    have h0 := hx.1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · have hi := tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have h := (hi.const_mul 2).add ((hi.pow 2).const_mul 6)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [d2, hψ, logPole_near] with x a b ⟨hx, h1⟩
    have h3 : Real.log x ≠ 0 := by linarith
    have h0 := hx.1
    rw [a, b, sub_zero, abs_of_pos h0]
    field_simp
    ring

/-- `f` is zero or bent off the points `0`, `e⁻²` and `e⁻¹`. -/
theorem logPole_bent (hx : x ∈ Ioo 0 (Real.exp (-1))) (h : x ≠ Real.exp (-2)) :
    Bent logPole x := by
  have h1 := log_lt_neg_one hx
  have h0 := hx.1
  have h3 : Real.log x ≠ 0 := by linarith
  have h4 : Real.log x + 2 ≠ 0 := fun h4 => h (by
    rw [← Real.exp_log h0]; congr 1; linarith)
  refine .of_eqOn isOpen_Ioo hx logPole_eqOn (fun y hy => logPole_d1 hy) (fun y hy => logPole_d2 hy)
    ?_ (by positivity) (div_ne_zero (neg_ne_zero.2 h4) (by positivity))
    (div_ne_zero (ne_of_gt ?_) (by positivity))
  · exact contDiffAt_const.div (contDiffAt_id.mul ((Real.contDiffAt_log.2 h0.ne').pow 2))
      (by positivity)
  · nlinarith [sq_nonneg (2 * Real.log x + 3)]

/-- **The density `1/(x log² x)` on `(0, 1/e)` is in the class.** The order at the pole is 1, with
the logarithmic limit `-2`. -/
theorem logPole_inClass : Shape logPole ∧ LogShape logPole ∧ GapEnds logPole ∧
    IsDomain logPole (Icc 0 (Real.exp (-1))) := by
  have p1 := Real.exp_pos (-1)
  have p2 : Real.exp (-2) ∈ Ioo 0 (Real.exp (-1)) :=
    ⟨Real.exp_pos _, Real.exp_lt_exp.2 (by norm_num)⟩
  have smooth : ∀ x, 0 < x → Real.log x ≠ 0 →
      ContDiffAt ℝ 1 (fun x => 1 / (x * Real.log x ^ 2)) x := fun x h0 h3 =>
    contDiffAt_const.div (contDiffAt_id.mul ((Real.contDiffAt_log.2 h0.ne').pow 2))
      (by positivity)
  have q2 := smooth _ p2.1 (by simp)
  have e2 : ∀ᶠ x in 𝓝 (Real.exp (-2)), logPole x = 1 / (x * Real.log x ^ 2) :=
    logPole_eqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds p2)
  suffices key : Shape logPole ∧ LogShape logPole ∧ GapEnds logPole from ⟨key.1, key.2.1, key.2.2,
    isDomain_indicator isClosed_Icc ordConnected_Icc Ioo_subset_Icc_self⟩
  refine inClass logPole_density {0, Real.exp (-2), Real.exp (-1)} (fun x hx => ?_)
    (.of_zero (.inl rfl) ((eventually_gt_atTop (Real.exp (-1))).mono
      fun x hx => logPole_out fun h => hx.not_gt h.2))
    (.of_zero (.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => logPole_out fun h =>
      hx.not_gt h.1)) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact .inl ⟨0, (eventually_lt_nhds h).mono fun y hy => logPole_out fun h => hy.not_gt h.1⟩
    rcases lt_or_gt_of_ne hx.2.2 with h' | h'
    · exact .inr (logPole_bent ⟨h, h'⟩ hx.2.1)
    · exact .inl ⟨0, (eventually_gt_nhds h').mono fun y hy => logPole_out fun h => hy.not_gt h.2⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨logPole_goodEnd, .of_const (c := 0) (.inr rfl) (eventually_nhdsWithin_of_forall
        fun x (hx : x < 0) => logPole_out fun h => hx.not_gt h.1)⟩,
      ⟨.of_eq (.inl rfl) (nhdsWithin_le_nhds e2) q2 (by have := p2.1; simp; positivity),
        .of_eq (.inr rfl) (nhdsWithin_le_nhds e2) q2 (by have := p2.1; simp; positivity)⟩,
      .of_const (c := 0) (.inl rfl) (eventually_nhdsWithin_of_forall
        fun x (hx : _ < x) => logPole_out fun h => hx.not_gt h.2),
      .of_eq (.inr rfl) ?_ (smooth _ p1 (by simp)) (by simp [p1])⟩
    filter_upwards [Ioo_mem_nhdsLT p1] with x hx using logPole_eqOn hx

theorem logPole_flats : Flats logPole fun k : Fin 0 => k.elim0 := by
  refine flats_of_slope {Real.exp (-2)} (fun x hx => ?_) _
  by_cases h : x ∈ Ioo 0 (Real.exp (-1))
  · exact .inl (logPole_bent h (Finset.mem_singleton.not.1 hx)).slope
  · exact .inr (logPole_out h)

/-- **The pole `1/(x log² x)`** on `(0, 1/e)`. -/
theorem logPole_classicLimit (hD : IsDomain logPole D) : ClassicLimit limitVar logPole D :=
  classicLimit_all logPole_inClass.1 hD logPole_flats

/-- This pole is critical, as the tail in `logSq_critical`. So `normalLimit_plain` says nothing on
it, and `logPole_classicLimit` needs the full `normalLimit`. -/
theorem logPole_critical : ¬ NoCritical logPole := by
  intro h
  have hu : Tendsto logPole (𝓝[>] 0) atTop := by
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).pow 2
    rw [zero_pow two_ne_zero] at h1
    have h2 : Tendsto (fun x => (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [logPole_near] with x ⟨hx, h3⟩
      have h0 := hx.1
      have h4 : Real.log x ≠ 0 := by linarith
      exact mem_Ioi.2 (by positivity)
    refine (tendsto_inv_nhdsGT_zero.comp h2).congr' ?_
    filter_upwards [logPole_near] with x ⟨hx, _⟩
    have h0 := hx.1.le
    rw [Function.comp_apply, logPole_eqOn hx, mul_pow, ← Real.rpow_natCast (x ^ _),
      ← Real.rpow_mul h0]
    norm_num
    ring
  refine (end_kind logPole_inClass.1 (.right 0)).elim (fun ⟨c, hc⟩ => ?_)
    fun he => h _ he ⟨logPole_order_lim, hu⟩
  have hc : ∀ᶠ x in 𝓝[>] (0 : ℝ), logPole x = c := hc
  obtain ⟨x, h1, h2⟩ := (hc.and (hu.eventually_gt_atTop c)).exists
  exact h2.ne' h1

/-! ## All in one statement -/

/-- **The normal limit for named densities**, with one variance `v` for all of them: also for the
critical tail `1/(x log² x)` and for the critical pole `1/(x log² x)`. -/
theorem named_normalLimit_all : ∃ v : ℝ≥0, 0 < v ∧
    (∀ (μ : ℝ) (s : ℝ≥0), s ≠ 0 → ClassicLimit v (gaussianPDFReal μ s) univ) ∧
    (∀ (a : ℝ) (γ : ℝ≥0), γ ≠ 0 → ClassicLimit v (cauchyPDFReal a γ) univ) ∧
    (∀ r : ℝ, 0 < r → ClassicLimit v (exponentialPDFReal r) (Ici 0)) ∧
    (∀ a r : ℝ, 0 < a → 0 < r → ClassicLimit v (gammaPDFReal a r) (Ici 0)) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → (α ≠ 1 ∨ β ≠ 1) → ClassicLimit v (betaPDFReal α β) (Icc 0 1)) ∧
    (∀ a b : ℝ, a < b → UniformLimit (uniformOn a b) (Icc a b)) ∧
    ClassicLimit v logSq (Ici (Real.exp 1)) ∧ ClassicLimit v logPole (Icc 0 (Real.exp (-1))) :=
  ⟨limitVar, limitVar_pos, fun μ _ hs => normal_classicLimit μ hs (isDomain_univ _),
    fun a _ hγ => cauchy_classicLimit a hγ (isDomain_univ _),
    fun _ hr => exponential_classicLimit hr (gamma_inClass one_pos hr).2.2.2,
    fun _ _ ha hr => gamma_classicLimit ha hr (gamma_inClass ha hr).2.2.2,
    fun _ _ hα hβ h => beta_classicLimit hα hβ h (beta_inClass hα hβ).2.2.2,
    fun _ _ hab => uniformOn_limit hab (isDomain_indicator isClosed_Icc ordConnected_Icc le_rfl),
    logSq_classicLimit logSq_inClass.2.2.2.1, logPole_classicLimit logPole_inClass.2.2.2⟩

end TameBins
