module

public import Information.Classical
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # A potential for balanced and unbalanced interval splits

The cubic is continued along its tangent at the scale where A t³ = 6 B.
Using the polynomial inequality to test the branch also handles vanishing A or B.
The pointwise split bound has no restriction on the split proportions. -/
open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information

def coeff (A B : ℝ) := classicalK * (A*B^2)^(1/3:ℝ)
def F (A B t : ℝ) := if A*t^3 ≤ 6*B then A*t^3/12 else coeff A B*t-B

local notation "γ" => gaussianReal 0 1

def G (a b t : ℝ) := ∫ z, F (a^2) (b*z^2) t ∂γ
def haarK := classicalK * ∫ z, |z|^(4/3:ℝ) ∂γ

variable {A B u v t b : ℝ}

theorem coeff_cube (hA : 0 ≤ A) (B : ℝ) : coeff A B ^ 3 = 9/16 * A * B^2 := by
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hpow : ((A*B^2)^(1/3:ℝ))^3 = A*B^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ A*B^2)]; norm_num
  rw [coeff, classicalK, mul_pow, div_pow, mul_pow, h6, hpow]
  ring

theorem coeff_nonneg (hA : 0 ≤ A) (B : ℝ) : 0 ≤ coeff A B := by
  unfold coeff classicalK
  positivity

private theorem tangent_le (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    coeff A B*t-B ≤ A*t^3/12 := by
  rw [sub_le_iff_le_add]
  by_contra! h
  have hlt := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow (coeff A B), coeff_cube hA] at hlt
  have hh := mul_nonneg (sq_nonneg (A*t^3/6-B)) (show 0 ≤ A*t^3/12+4*B by positivity)
  linarith

theorem F_lower (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    coeff A B*t-B ≤ F A B t := by
  unfold F
  split
  · exact tangent_le hA hB ht
  · exact le_rfl

theorem F_upper (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    F A B t ≤ A*t^3/12 := by
  unfold F
  split
  · exact le_rfl
  · exact tangent_le hA hB ht

theorem F_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    0 ≤ F A B t := by
  unfold F
  split
  · positivity
  rename_i h
  rw [sub_nonneg]
  by_contra! hlt
  have hd := pow_lt_pow_left₀ hlt (mul_nonneg (coeff_nonneg hA B) ht) (by decide : 3 ≠ 0)
  rw [mul_pow (coeff A B), coeff_cube hA] at hd
  linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg B), pow_nonneg hB 3]

private theorem split_long (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 6*B < A*u^3) :
    F A B (u+v) - F A B u - F A B v ≤ A*(u+v)*u*v/4 := by
  have hcu : coeff A B ≤ A*u^2/4 := by
    by_contra! h
    have hd := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    rw [coeff_cube hA] at hd
    have hsq := pow_le_pow_left₀ (by positivity) hl.le 2
    linarith [mul_le_mul_of_nonneg_left hsq hA]
  have hplus : 6*B < A*(u+v)^3 :=
    hl.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (by linarith) 3) hA)
  rw [F, ite_eq_right hplus.not_ge, F, ite_eq_right hl.not_ge]
  linarith [F_nonneg hA hB hv, mul_le_mul_of_nonneg_right hcu hv,
    show 0 ≤ A*u*v^2 by positivity]

theorem F_split (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    F A B (u+v) - F A B u - F A B v ≤ min (A*(u+v)*u*v/4) B := by
  apply le_min
  · rcases le_or_gt (A*u^3) (6*B) with h1|h1
    · rcases le_or_gt (A*v^3) (6*B) with h2|h2
      · rw [show F A B u = _ from ite_eq_left h1, show F A B v = _ from ite_eq_left h2]
        linarith [F_upper hA hB (add_nonneg hu hv)]
      · rw [add_comm u v]
        linarith [split_long hA hB hv hu h2]
    · exact split_long hA hB hu hv h1
  · rcases le_or_gt (A*(u+v)^3) (6*B) with h|h
    · linarith [F_upper hA hB (add_nonneg hu hv), F_nonneg hA hB hu, F_nonneg hA hB hv]
    · rw [F, ite_eq_right h.not_ge]
      linarith [F_lower hA hB hu, F_lower hA hB hv]

/-- The same normal can represent the expectation of each node charge. This
coupling only uses linearity of expectation, no independence of coefficients. -/
theorem coeff_gaussian (a : ℝ) (hb : 0 ≤ b) (z : ℝ) :
    coeff (a^2) (b*z^2) = classicalK * (b * |a|)^(2/3:ℝ) * |z|^(4/3:ℝ) := by
  have h₁ : ((b * |a|)^(2/3:ℝ))^3 = b^2*a^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
  have h₂ : (|z|^(4/3:ℝ))^3 = z^4 := by
    rw [← Real.rpow_mul_natCast (abs_nonneg z)]
    norm_num
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  apply (pow_left_inj₀ (coeff_nonneg (sq_nonneg a) _) (by unfold classicalK; positivity)
    (by decide : 3 ≠ 0)).mp
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  rw [coeff_cube (sq_nonneg _), mul_pow _ (|z|^(4/3:ℝ)), mul_pow classicalK, h₁, h₂, classicalK, div_pow, mul_pow (2:ℝ), h6]
  ring

theorem normalMoment_integrable : Integrable (fun z : ℝ => |z|^(4/3:ℝ)) γ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (4/3)).integrable_norm_rpow
    (by norm_num) (by simp)
  simpa [Real.norm_eq_abs] using h

theorem F_integrable (a : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Integrable (fun z => F (a^2) (b*z^2) t) γ := by
  refine Integrable.of_mem_Icc 0 (a^2*t^3/12) ?_ (ae_of_all _ fun z =>
    ⟨F_nonneg (sq_nonneg a) (by positivity) ht, F_upper (sq_nonneg a) (by positivity) ht⟩)
  apply Measurable.aemeasurable
  unfold F coeff
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop)

theorem G_upper (a : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : G a b t ≤ a^2*t^3/12 := by
  refine (integral_mono (F_integrable a hb ht) (integrable_const _)
    (fun z => F_upper (sq_nonneg a) (by positivity) ht)).trans_eq ?_
  simp

theorem G_lower (a : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    haarK*(b*|a|)^(2/3:ℝ)*t-b ≤ G a b t := by
  have hs : Integrable (fun z : ℝ => z^2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hs' : ∫ z, z^2 ∂γ = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  let c := classicalK * (b * |a|)^(2/3:ℝ)
  have hh := (normalMoment_integrable.const_mul c).mul_const t
  have hm := integral_mono (hh.sub (hs.const_mul b)) (F_integrable a hb ht) (fun z => by
    simp only [Pi.sub_apply]
    rw [show c * |z|^(4/3:ℝ) = coeff (a^2) (b*z^2) from (coeff_gaussian a hb z).symm]
    exact F_lower (sq_nonneg a) (by positivity) ht)
  simp only [Pi.sub_apply] at hm
  rw [integral_sub hh (hs.const_mul b), integral_mul_const, integral_const_mul,
    integral_const_mul, hs'] at hm
  refine le_trans (le_of_eq ?_) hm
  unfold c haarK
  ring

theorem G_split (a : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    G a b (u+v) - G a b u - G a b v ≤
      ∫ z, min (a^2*(u+v)*u*v/4) (b*z^2) ∂γ := by
  have hi := F_integrable a hb (add_nonneg hu hv)
  have hj := F_integrable a hb hu
  have hk := F_integrable a hb hv
  have hmin : Integrable (fun z => min (a^2*(u+v)*u*v/4) (b*z^2)) γ :=
    Integrable.of_mem_Icc 0 (a^2*(u+v)*u*v/4) (by fun_prop)
      (ae_of_all _ fun _ => ⟨le_min (by positivity) (by positivity),min_le_left _ _⟩)
  unfold G
  have hi2 : Integrable (fun z => F (a^2) (b*z^2) (u+v) - F (a^2) (b*z^2) u) γ := hi.sub hj
  rw [← integral_sub hi hj, ← integral_sub hi2 hk]
  exact integral_mono ((hi.sub hj).sub hk) hmin fun z =>
    F_split (sq_nonneg a) (by positivity) hu hv

end OracleCount.HaarRisk
