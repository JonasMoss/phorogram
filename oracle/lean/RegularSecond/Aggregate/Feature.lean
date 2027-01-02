module

public import RegularSecond.Aggregate.Reference

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

structure Feature (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  bdd : ∃ B, ∀ x, |h x| ≤ B
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |h x - h y| ≤ L * |x-y|
  center : ∫ x, h x ∂unitVol = 0
  norm : energy h ≤ 1

variable {h : ℝ → ℝ}

theorem zero_feature : Feature (fun _ => 0) :=
  ⟨continuous_const, ⟨0, by simp⟩, ⟨0, le_rfl, by simp⟩, by simp, by simp [energy]⟩

theorem hat_feature (w j : ℕ) : Feature (triangle w j) := by
  let t := fun y : ℝ => max 0 (1 - |64 * y - j| / w)
  let a := ∫ y in (0:ℝ)..1, t y
  let g := fun x => t x - a
  let b := √(energy g)
  have ht : Continuous t := by unfold t; fun_prop
  have hg : Continuous g := ht.sub continuous_const
  have eq : triangle w j = fun x => g x / b := by
    unfold triangle b energy
    dsimp only
    rw [ii_eq (fun y => (t y - a)^2)]
  have := unitVol_isProb
  rw [eq]
  refine ⟨hg.div_const _, ⟨(1+|a|)/|b|, fun x => ?_⟩,
    ⟨(64 / (w:ℝ)) / |b|, by positivity, fun x y => ?_⟩, ?_, ?_⟩
  · rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have h1 : |t x| ≤ 1 := by
      unfold t
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (by positivity))
    exact (abs_sub _ _).trans (add_le_add_left h1 _)
  · rw [← sub_div, abs_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    unfold g
    rw [sub_sub_sub_cancel_right]
    have ha := abs_abs_sub_abs_le_abs_sub (64*x-j) (64*y-j)
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<64)] at ha
    have he : |(1 - |64*x-j| / w) - (1 - |64*y-j| / w)| ≤ 64 / (w:ℝ) * |x-y| := by
      rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_nonneg (show (0:ℝ) ≤ w by positivity),
        abs_sub_comm, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ha (by positivity)
    unfold t
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) he)
  · rw [integral_div]
    unfold g
    rw [integral_sub (l2_int (cont_memLp ht)) (integrable_const _)]
    simp [a, ii_eq]
  · unfold energy
    simp_rw [div_pow]
    rw [integral_div]
    change energy g / b^2 ≤ 1
    have h0 : 0 ≤ energy g := integral_nonneg fun _ => sq_nonneg _
    rw [show b^2 = energy g from Real.sq_sqrt h0]
    exact div_self_le_one _

def model (h : ℝ → ℝ) (a : ℝ) := fun x => 1 + a*h x

theorem model_mem (hh : Feature h) (a : ℝ) : MemLp (model h a) 2 unitVol :=
  cont_memLp (continuous_const.add (continuous_const.mul hh.cont))

theorem correct (hf : UnitH1 f f') (hh : Feature h) (he : energy f - 1 ≤ pop f h ^ 2) :
    f =ᵐ[unitVol] model h (pop f h) := by
  have := unitVol_isProb
  let a := pop f h
  have hF := hf.memLp.restrict (s := Ioc (0:ℝ) 1)
  have hH := cont_memLp hh.cont
  have hi : Integrable (fun x => (f x - model h a x)^2) unitVol :=
    (hF.sub (model_mem hh a)).integrable_sq
  have hid : ∫ x, (f x - model h a x)^2 ∂unitVol =
      energy f + 1 + a^2 * energy h - 2*1 - 2*a*a + 2*a*0 := by
    have ha : ∫ x, f x * h x ∂unitVol = a := (obs_int hf h).symm
    have hm : ∫ x, f x ∂unitVol = 1 := (ii_eq f).symm.trans hf.mass
    have hF' : MemLp f 2 unitVol := hF
    have i1 := hF'.integrable_sq.add (integrable_const (1:ℝ))
    have i2 := i1.add (hH.integrable_sq.const_mul (a^2))
    have i3 := i2.sub ((l2_int hF').const_mul 2)
    have i4 := i3.sub ((hF'.integrable_mul hH).const_mul (2*a))
    have e (x) : (f x - model h a x)^2 =
        f x^2 + 1 + a^2*h x^2 - 2*f x - 2*a*(f x*h x) + 2*a*h x := by unfold model; ring
    simp_rw [e]
    erw [integral_add i4 ((l2_int hH).const_mul _), integral_sub i3 ((hF'.integrable_mul hH).const_mul _),
      integral_sub i2 ((l2_int hF').const_mul _), integral_add i1 (hH.integrable_sq.const_mul _),
      integral_add hF'.integrable_sq (integrable_const _)]
    simp only [integral_const_mul, Pi.mul_apply, ha, hm, hh.center, integral_const, probReal_univ, one_smul, energy]
  have hz : ∫ x, (f x - model h a x)^2 ∂unitVol = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    change energy f - 1 ≤ a^2 at he
    linarith [mul_le_mul_of_nonneg_left hh.norm (sq_nonneg a)]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end OracleCount.RegularSecond.Aggregate
