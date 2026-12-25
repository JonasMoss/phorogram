module

public import TameBins.NamedBasic
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic

/-!
# Beta densities

All of them are in the class, with a pole at 0 for `α < 1` and a pole at 1 for `β < 1`. The count
law holds for all of them except the uniform density.
-/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {α β x : ℝ}

/-- The density on (0,1). -/
def betaBody (α β x : ℝ) : ℝ := 1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)

theorem beta_eqOn (α β : ℝ) : EqOn (betaPDFReal α β) (betaBody α β) (Ioo 0 1) := fun x hx => by
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, betaBody]

theorem beta_out (hx : x ≤ 0 ∨ 1 ≤ x) : betaPDFReal α β x = 0 := by
  rw [betaPDFReal, ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases hx with h | h <;> linarith

theorem betaBody_pos (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < betaBody α β x :=
  beta_eqOn α β hx ▸ betaPDFReal_pos hx.1 hx.2 hα hβ

theorem betaBody_deriv (α β : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (betaBody α β) (betaBody α β x * ((α - 1) / x - (β - 1) / (1 - x))) x := by
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  refine (((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.1.ne')).const_mul
    (1 / beta α β)).mul (((hasDerivAt_id x).const_sub 1).rpow_const (p := β - 1)
      (Or.inl h1))).congr_deriv ?_
  simp only [id]
  rw [betaBody, Real.rpow_sub_one hx.1.ne' (α - 1), Real.rpow_sub_one h1 (β - 1)]
  ring

theorem betaBody_smooth (α β : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 (betaBody α β) x :=
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl hx.1.ne'))).mul
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_pos.2 hx.2).ne')

theorem beta_deriv (α β : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (betaPDFReal α β) x =
    betaPDFReal α β x * ((α - 1) / x - (β - 1) / (1 - x)) := by
  rw [deriv_eq_of_eqOn isOpen_Ioo (beta_eqOn α β) (fun y hy => betaBody_deriv α β hy) hx,
    beta_eqOn α β hx]

theorem beta_density (hα : 0 < α) (hβ : 0 < β) : Density (betaPDFReal α β) := by
  refine density_of_lintegral (measurable_betaPDFReal α β) (fun x => ?_)
    (lintegral_betaPDF_eq_one hα hβ)
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 hα hβ).le
  · rw [betaPDFReal, ite_eq_right h]

theorem rpow_le_of_half {y : ℝ} (s : ℝ) (h1 : 1 / 2 ≤ y) (h2 : y ≤ 1) :
    y ^ s ≤ 1 + (1 / 2 : ℝ) ^ s := by
  have h3 : (0 : ℝ) < (1 / 2) ^ s := by positivity
  rcases le_total 0 s with h | h
  · linarith [Real.rpow_le_one (by linarith) h2 h]
  · linarith [Real.rpow_le_rpow_of_nonpos (by norm_num) h1 h]

/-- The right side of 0. -/
theorem beta_zero (hα : 0 < α) (hβ : 0 < β) :
    GoodEnd (betaPDFReal α β) (𝓝[>] 0) (fun x => |x - 0|) ∧
      IntegrableAtFilter (fun x => √|deriv (betaPDFReal α β) x|) (𝓝[>] 0) := by
  have hB := beta_pos hα hβ
  refine goodEnd_of_power (p := α - 1) (C := 1 / beta α β * (1 + (1 / 2 : ℝ) ^ (β - 1)))
    (K := 2 * |β - 1|) (Or.inl rfl) (by linarith) (fun x => -((β - 1) / (1 - x))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have h1 : 1 / 2 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 - x := by linarith
  have h0 := betaPDFReal_pos hx'.1 hx'.2 hα hβ
  have hx0 := hx.1
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [beta_eqOn α β hx', sub_zero, abs_of_pos hx0, betaBody]
    have := rpow_le_of_half (β - 1) h1 (by linarith)
    calc 1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)
        ≤ 1 / beta α β * x ^ (α - 1) * (1 + (1 / 2 : ℝ) ^ (β - 1)) := by gcongr
      _ = _ := by ring
  · rw [beta_deriv α β hx', sub_zero, abs_mul, abs_of_pos h0, abs_of_pos hx0,
      show α - 1 + x * -((β - 1) / (1 - x)) = x * ((α - 1) / x - (β - 1) / (1 - x)) by
        field_simp; ring, abs_mul, abs_of_pos hx0]
    ring
  · rw [abs_neg, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    nlinarith [abs_nonneg (β - 1)]

/-- The left side of 1. -/
theorem beta_one (hα : 0 < α) (hβ : 0 < β) :
    GoodEnd (betaPDFReal α β) (𝓝[<] 1) (fun x => |x - 1|) ∧
      IntegrableAtFilter (fun x => √|deriv (betaPDFReal α β) x|) (𝓝[<] 1) := by
  have hB := beta_pos hα hβ
  refine goodEnd_of_power (p := β - 1) (C := 1 / beta α β * (1 + (1 / 2 : ℝ) ^ (α - 1)))
    (K := 2 * |α - 1|) (Or.inr rfl) (by linarith) (fun x => -((α - 1) / x)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have h2 : 0 < 1 - x := sub_pos.2 hx.2
  have h0 := betaPDFReal_pos hx'.1 hx'.2 hα hβ
  have hx0 := hx'.1
  have e : |x - 1| = 1 - x := by rw [abs_sub_comm, abs_of_pos h2]
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [beta_eqOn α β hx', e, betaBody]
    have := rpow_le_of_half (α - 1) hx.1.le hx.2.le
    calc 1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)
        ≤ 1 / beta α β * (1 + (1 / 2 : ℝ) ^ (α - 1)) * (1 - x) ^ (β - 1) := by gcongr
      _ = _ := by ring
  · rw [beta_deriv α β hx', e, abs_mul, abs_of_pos h0,
      show β - 1 + (1 - x) * -((α - 1) / x) = -((1 - x) * ((α - 1) / x - (β - 1) / (1 - x))) by
        field_simp; ring, abs_neg, abs_mul, abs_of_pos h2]
    ring
  · rw [abs_neg, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    nlinarith [abs_nonneg (α - 1), hx.1]

theorem beta_near_out {z : ℝ} (hz : z < 0 ∨ 1 < z) : ∀ᶠ x in 𝓝 z, betaPDFReal α β x = 0 := by
  rcases hz with h | h
  · exact (eventually_lt_nhds h).mono fun y hy => beta_out (Or.inl hy.le)
  · exact (eventually_gt_nhds h).mono fun y hy => beta_out (Or.inr hy.le)

/-- **Every beta density is in the class.** -/
theorem beta_inClass (hα : 0 < α) (hβ : 0 < β) : Shape (betaPDFReal α β) ∧
    LogShape (betaPDFReal α β) ∧ GapEnds (betaPDFReal α β) ∧
      IsDomain (betaPDFReal α β) (Icc 0 1) := by
  set N : ℝ[X] := C (α - 1) - C (α - 1 + (β - 1)) * X with hN
  set Q : ℝ[X] := N ^ 2 - C (α - 1) * (1 - X) ^ 2 - C (β - 1) * X ^ 2 with hQ
  suffices key : Shape (betaPDFReal α β) ∧ LogShape (betaPDFReal α β) ∧
      GapEnds (betaPDFReal α β) from ⟨key.1, key.2.1, key.2.2, isClosed_Icc, ordConnected_Icc,
        fun x hx => beta_out (by
          by_contra! h
          exact hx ⟨h.1.le, h.2.le⟩)⟩
  refine inClass (beta_density hα hβ) ({0, 1} ∪ (N.roots.toFinset ∪ Q.roots.toFinset))
    (fun x hx => ?_)
    (.of_zero (Or.inl rfl) ((eventually_gt_atTop 1).mono fun x hx => beta_out (Or.inr hx.le)))
    (.of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => beta_out (Or.inl hx.le)))
    fun z _ => ?_
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    by_cases hout : x < 0 ∨ 1 < x
    · exact Or.inl ⟨0, beta_near_out hout⟩
    have hx' : x ∈ Ioo (0 : ℝ) 1 := by
      push Not at hout
      exact ⟨lt_of_le_of_ne hout.1 (Ne.symm hx.1.1), lt_of_le_of_ne hout.2 hx.1.2⟩
    by_cases h1 : α = 1 ∧ β = 1
    · -- the uniform density
      refine Or.inl ⟨1 / beta α β, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
      rw [beta_eqOn α β hy, betaBody, h1.1, h1.2]
      simp
    have hN0 : N ≠ 0 := fun h => h1 (by
      have e0 := congrArg (fun P => Polynomial.eval 0 P) h
      have e1 := congrArg (fun P => Polynomial.eval 1 P) h
      simp only [hN, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at e0 e1
      constructor <;> linarith)
    refine Or.inr (bent_of_log (h := fun y => (α - 1) / y - (β - 1) / (1 - y))
      (h₁ := fun y => -(α - 1) / y ^ 2 - (β - 1) / (1 - y) ^ 2)
      (d := fun y => y * (1 - y)) (N := N) (Q := Q) isOpen_Ioo hx' (beta_eqOn α β)
      (fun y hy => betaBody_pos hα hβ hy) (fun y hy => betaBody_deriv α β hy) (fun y hy => ?_)
      (betaBody_smooth α β hx') (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
      hN0 hx.2.1 hx.2.2)
    all_goals
      have p1 : y ≠ 0 := hy.1.ne'
      have p2 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
    · have h2 := ((hasDerivAt_inv p1).const_mul (α - 1)).sub
        ((((hasDerivAt_id y).const_sub 1).inv p2).const_mul (β - 1))
      refine (h2.congr_deriv (by simp only [id]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      simp [div_eq_mul_inv]
    · exact mul_ne_zero p1 p2
    · simp only [hN, eval_sub, eval_mul, eval_C, eval_X]
      field_simp
      ring
    · simp only [hQ, hN, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one]
      field_simp
      ring
  · by_cases hout : z < 0 ∨ 1 < z
    · exact ⟨.of_const (Or.inl rfl) (nhdsWithin_le_nhds (beta_near_out hout)),
        .of_const (Or.inr rfl) (nhdsWithin_le_nhds (beta_near_out hout))⟩
    push Not at hout
    rcases hout.1.eq_or_lt with rfl | h0
    · exact ⟨(beta_zero hα hβ).1, .of_const (c := 0) (Or.inr rfl)
        (eventually_nhdsWithin_of_forall fun x hx => beta_out (Or.inl (le_of_lt hx)))⟩
    rcases hout.2.eq_or_lt with rfl | h1
    · exact ⟨.of_const (c := 0) (Or.inl rfl)
        (eventually_nhdsWithin_of_forall fun x hx => beta_out (Or.inr (le_of_lt hx))),
        (beta_one hα hβ).1⟩
    have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have h1 : ∀ᶠ x in 𝓝 z, betaPDFReal α β x = betaBody α β x :=
      (beta_eqOn α β).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
    have h2 := (betaBody_smooth α β hz).of_le (m := 1) (by norm_num)
    exact ⟨.of_eq (Or.inl rfl) (nhdsWithin_le_nhds h1) h2 (betaBody_pos hα hβ hz),
      .of_eq (Or.inr rfl) (nhdsWithin_le_nhds h1) h2 (betaBody_pos hα hβ hz)⟩

theorem beta_rate (hα : 0 < α) (hβ : 0 < β) : Integrable (rate (betaPDFReal α β)) := by
  refine rate_integrable_of_sqrt (beta_inClass hα hβ).1
    (sqrt_of_zero (Or.inl rfl) ((eventually_gt_atTop 1).mono fun x hx => beta_out (Or.inr hx.le)))
    (sqrt_of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun x hx => beta_out (Or.inl hx.le)))
    fun z hz => ?_
  by_cases hout : z < 0 ∨ 1 < z
  · exact (notMem_poles_of_const (beta_near_out hout) hz).elim
  push Not at hout
  rcases hout.1.eq_or_lt with rfl | h0
  · exact ⟨(beta_zero hα hβ).2, sqrt_of_const (c := 0) (Or.inr rfl)
      (eventually_nhdsWithin_of_forall fun x hx => beta_out (Or.inl (le_of_lt hx)))⟩
  rcases hout.2.eq_or_lt with rfl | h1
  · exact ⟨sqrt_of_const (c := 0) (Or.inl rfl)
      (eventually_nhdsWithin_of_forall fun x hx => beta_out (Or.inr (le_of_lt hx))),
      (beta_one hα hβ).2⟩
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  exact (notMem_poles_of_continuousAt ((betaBody_smooth α β hz').continuousAt.congr
    ((beta_eqOn α β).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz')).symm) hz).elim

/-- **The count law for beta densities** other than the uniform one, with bins in [0,1]. -/
theorem beta_countLaw (hα : 0 < α) (hβ : 0 < β) (h : α ≠ 1 ∨ β ≠ 1) :
    HasCountLaw (betaPDFReal α β) (Icc 0 1) := by
  refine hasCountLaw (beta_inClass hα hβ).1 (beta_inClass hα hβ).2.2.2 ?_ (beta_rate hα hβ)
  by_contra! h0
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, (α - 1) / x - (β - 1) / (1 - x) = 0 := fun x hx =>
    (mul_eq_zero.1 ((beta_deriv α β hx).symm.trans (h0 x))).resolve_left
      (betaPDFReal_pos hx.1 hx.2 hα hβ).ne'
  have h1 := key (1 / 2) (by norm_num)
  have h2 := key (1 / 3) (by norm_num)
  norm_num at h1 h2
  rcases h with h | h <;> exact h (by linarith)

end TameBins
