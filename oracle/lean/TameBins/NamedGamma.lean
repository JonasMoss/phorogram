module

public import TameBins.NamedBasic
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic

/-!
# Gamma densities

All of them are in the class, with a pole at zero for `a < 1` and a jump there for `a = 1`, and
`∫ (f |f'|)^(1/3)` is finite.
-/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {a r x : ℝ}

/-- The density on the positive half-line. -/
def gammaTail (a r x : ℝ) : ℝ := r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))

theorem gamma_eqOn (a r : ℝ) : EqOn (gammaPDFReal a r) (gammaTail a r) (Ioi 0) := fun x hx => by
  rw [gammaPDFReal, ite_eq_left (le_of_lt hx), gammaTail]

theorem gamma_of_neg (hx : x < 0) : gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.2 hx)]

theorem gammaTail_pos (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) : 0 < gammaTail a r x := by
  have := Real.Gamma_pos_of_pos ha
  unfold gammaTail
  positivity

theorem gammaTail_deriv (a r : ℝ) (hx : 0 < x) :
    HasDerivAt (gammaTail a r) (gammaTail a r x * ((a - 1) / x - r)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(r * x)) (-(r * 1)) x := ((hasDerivAt_id x).const_mul r).neg
  refine (((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hx.ne')).const_mul
    (r ^ a / Real.Gamma a)).mul h1.exp).congr_deriv ?_
  rw [gammaTail, Real.rpow_sub_one hx.ne' (a - 1)]
  ring

theorem gammaTail_smooth (a r : ℝ) (hx : 0 < x) : ContDiffAt ℝ 2 (gammaTail a r) x :=
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl hx.ne'))).mul (by fun_prop)

theorem gamma_deriv (a r : ℝ) (hx : 0 < x) :
    deriv (gammaPDFReal a r) x = gammaPDFReal a r x * ((a - 1) / x - r) := by
  rw [deriv_eq_of_eqOn isOpen_Ioi (gamma_eqOn a r) (fun y hy => gammaTail_deriv a r hy) hx,
    gamma_eqOn a r hx]

theorem gamma_density (ha : 0 < a) (hr : 0 < r) : Density (gammaPDFReal a r) :=
  density_of_lintegral (measurable_gammaPDFReal a r) (gammaPDFReal_nonneg ha hr)
    (lintegral_gammaPDF_eq_one ha hr)

/-- The right side of zero. -/
theorem gamma_zero (ha : 0 < a) (hr : 0 < r) :
    GoodEnd (gammaPDFReal a r) (𝓝[>] 0) (fun x => |x - 0|) ∧
      IntegrableAtFilter (fun x => √|deriv (gammaPDFReal a r) x|) (𝓝[>] 0) := by
  refine goodEnd_of_power (p := a - 1) (C := r ^ a / Real.Gamma a) (K := r) (Or.inl rfl)
    (by linarith) (fun _ => -r) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h0 := gamma_eqOn a r hx ▸ gammaTail_pos ha hr hx
  have hG := Real.Gamma_pos_of_pos ha
  refine ⟨h0, ?_, ?_, by rw [abs_neg, abs_of_pos hr]⟩
  · rw [gamma_eqOn a r hx, sub_zero, abs_of_pos hx, gammaTail]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))
  · rw [gamma_deriv a r hx, sub_zero, abs_mul, abs_of_pos h0, abs_of_pos hx]
    rw [show a - 1 + x * -r = x * ((a - 1) / x - r) by field_simp; ring, abs_mul, abs_of_pos hx]
    ring

/-- The right end of the line. -/
theorem gamma_top (ha : 0 < a) (hr : 0 < r) :
    GoodEnd (gammaPDFReal a r) atTop (fun x => |x|) ∧
      IntegrableAtFilter (fun x => √|deriv (gammaPDFReal a r) x|) atTop := by
  have hG := Real.Gamma_pos_of_pos ha
  have hg : IntegrableAtFilter (fun x => √|deriv (gammaPDFReal a r) x|) atTop := by
    refine integrableAt_of_decay (C := r ^ a / Real.Gamma a * (|a - 1| + r)) (Or.inl rfl) ?_
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 2) r hr).eventually_le_const
      one_pos, eventually_ge_atTop 1] with x h1 h2
    have hx : 0 < x := by linarith
    have h3 : |(a - 1) / x - r| ≤ |a - 1| + r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos hx, abs_of_pos hr]
      gcongr
      exact div_le_self (abs_nonneg _) h2
    have h4 : x ^ (a - 1) * Real.exp (-(r * x)) ≤ x ^ (-3 : ℝ) := by
      calc x ^ (a - 1) * Real.exp (-(r * x)) =
            x ^ (a + 2) * Real.exp (-r * x) * x ^ (-3 : ℝ) := by
            rw [show a - 1 = a + 2 + -3 by ring, Real.rpow_add hx, neg_mul]; ring
        _ ≤ 1 * x ^ (-3 : ℝ) := by gcongr
        _ = _ := one_mul _
    rw [gamma_deriv a r hx, gamma_eqOn a r hx, abs_mul, abs_of_pos (gammaTail_pos ha hr hx),
      abs_of_pos hx, gammaTail]
    calc r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * |(a - 1) / x - r|
        = r ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp (-(r * x))) * |(a - 1) / x - r| := by ring
      _ ≤ r ^ a / Real.Gamma a * x ^ (-3 : ℝ) * (|a - 1| + r) := by gcongr
      _ = _ := by ring
  refine ⟨.of_top (Or.inl ⟨Or.inl rfl, rfl⟩) ?_ hg, hg⟩
  have h1 : Tendsto (fun x => r * x - |a - 1|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hr)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h0 := gamma_eqOn a r hx ▸ gammaTail_pos ha hr hx
  rw [TameBins.order, gamma_deriv a r hx, abs_mul, abs_of_pos h0, mul_left_comm, mul_div_assoc,
    mul_comm (gammaPDFReal a r x), div_mul_cancel₀ _ h0.ne', ← abs_mul,
    show x * ((a - 1) / x - r) = (a - 1) - r * x by field_simp]
  have h2 := neg_abs_le (a - 1 - r * x)
  linarith [le_abs_self (a - 1)]

/-- **Every gamma density is in the class.** -/
theorem gamma_inClass (ha : 0 < a) (hr : 0 < r) : Shape (gammaPDFReal a r) ∧
    LogShape (gammaPDFReal a r) ∧ GapEnds (gammaPDFReal a r) ∧
      IsDomain (gammaPDFReal a r) (Ici 0) := by
  set N : ℝ[X] := C (a - 1) - C r * X with hN
  set Q : ℝ[X] := N ^ 2 - C (a - 1) with hQ
  have hN0 : N ≠ 0 := fun h => hr.ne' (by
    have e0 := congrArg (fun P => Polynomial.eval 0 P) h
    have e1 := congrArg (fun P => Polynomial.eval 1 P) h
    simp only [hN, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at e0 e1
    linarith)
  suffices key : Shape (gammaPDFReal a r) ∧ LogShape (gammaPDFReal a r) ∧
      GapEnds (gammaPDFReal a r) from ⟨key.1, key.2.1, key.2.2, isClosed_Ici, ordConnected_Ici,
        fun x hx => gamma_of_neg (not_le.1 hx)⟩
  refine inClass (gamma_density ha hr) ({0} ∪ (N.roots.toFinset ∪ Q.roots.toFinset))
    (fun x hx => ?_) (gamma_top ha hr).1
    (.of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => gamma_of_neg hx))
    fun z _ => ?_
  · simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact Or.inl ⟨0, (eventually_lt_nhds h).mono fun y hy => gamma_of_neg hy⟩
    refine Or.inr (bent_of_log (h := fun y => (a - 1) / y - r) (h₁ := fun y => -(a - 1) / y ^ 2)
      (d := fun y => y) (N := N) (Q := Q) isOpen_Ioi h (gamma_eqOn a r)
      (fun y hy => gammaTail_pos ha hr hy) (fun y hy => gammaTail_deriv a r hy) (fun y hy => ?_)
      (gammaTail_smooth a r h) (fun y hy => ne_of_gt hy) (fun y hy => ?_) (fun y hy => ?_)
      hN0 hx.2.1 hx.2.2)
    · have h1 := ((hasDerivAt_inv (ne_of_gt hy)).const_mul (a - 1)).sub_const r
      refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [div_eq_mul_inv]
    · have : y ≠ 0 := ne_of_gt hy
      simp only [hN, eval_sub, eval_mul, eval_C, eval_X]
      field_simp
    · have : y ≠ 0 := ne_of_gt hy
      simp only [hQ, hN, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      field_simp
      ring
  · rcases lt_trichotomy z 0 with h | rfl | h
    · have h1 := (eventually_lt_nhds h).mono fun y hy => gamma_of_neg (a := a) (r := r) hy
      exact ⟨.of_const (Or.inl rfl) (nhdsWithin_le_nhds h1),
        .of_const (Or.inr rfl) (nhdsWithin_le_nhds h1)⟩
    · exact ⟨(gamma_zero ha hr).1, .of_const (c := 0) (Or.inr rfl)
        (eventually_nhdsWithin_of_forall fun x hx => gamma_of_neg hx)⟩
    · have h1 : ∀ᶠ x in 𝓝 z, gammaPDFReal a r x = gammaTail a r x :=
        (gamma_eqOn a r).eventuallyEq_of_mem (Ioi_mem_nhds h)
      have h2 := (gammaTail_smooth a r h).of_le (m := 1) (by norm_num)
      exact ⟨.of_eq (Or.inl rfl) (nhdsWithin_le_nhds h1) h2 (gammaTail_pos ha hr h),
        .of_eq (Or.inr rfl) (nhdsWithin_le_nhds h1) h2 (gammaTail_pos ha hr h)⟩

theorem gamma_rate (ha : 0 < a) (hr : 0 < r) : Integrable (rate (gammaPDFReal a r)) := by
  refine rate_integrable_of_sqrt (gamma_inClass ha hr).1 (gamma_top ha hr).2
    (sqrt_of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => gamma_of_neg hx))
    fun z hz => ?_
  rcases lt_trichotomy z 0 with h | rfl | h
  · exact (notMem_poles_of_const
      ((eventually_lt_nhds h).mono fun y hy => gamma_of_neg (a := a) (r := r) hy) hz).elim
  · exact ⟨(gamma_zero ha hr).2, sqrt_of_const (c := 0) (Or.inr rfl)
      (eventually_nhdsWithin_of_forall fun x hx => gamma_of_neg hx)⟩
  · exact (notMem_poles_of_continuousAt ((gammaTail_smooth a r h).continuousAt.congr
      ((gamma_eqOn a r).eventuallyEq_of_mem (Ioi_mem_nhds h)).symm) hz).elim

/-- **The count law for gamma densities**, with bins in the half-line. -/
theorem gamma_countLaw (ha : 0 < a) (hr : 0 < r) : HasCountLaw (gammaPDFReal a r) (Ici 0) := by
  refine hasCountLaw (gamma_inClass ha hr).1 (gamma_inClass ha hr).2.2.2 ?_ (gamma_rate ha hr)
  have hx : 0 < (|a - 1| + 1) / r := by positivity
  refine ⟨_, (gamma_deriv a r hx).trans_ne (mul_ne_zero ?_ ?_)⟩
  · exact (gamma_eqOn a r hx ▸ gammaTail_pos ha hr hx).ne'
  · intro h
    rw [sub_eq_zero, div_eq_iff hx.ne', mul_div_cancel₀ _ hr.ne'] at h
    linarith [le_abs_self (a - 1)]

/-- The same with bins on the whole line. -/
theorem gamma_countLaw_line (ha : 0 < a) (hr : 0 < r) : HasCountLaw (gammaPDFReal a r) univ :=
  (gamma_countLaw ha hr).domain (gamma_inClass ha hr).1 (isDomain_univ _)

end TameBins
