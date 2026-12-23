module

public import LineRisk.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # A density on [0,1] that is a rescaled copy of f

For any o and W > 0 there is a density φ on [0,1] with a square integrable slope and
φ(y) = W f(o + W y) on [1/8,7/8]. The density f may vanish anywhere. So φ is W f(o + W y) times a
trapezoid, plus a multiple of a tent on [0,1/8] that carries the missing mass. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk
variable {f : ℝ → ℝ}

/-! ### Densities in H¹ of the line -/

theorem lineH1_cont (h : LineH1 f) : Continuous f := continuous_iff_continuousAt.mpr fun x => by
  have h1 := (h.ac (x-1) (x+1)).continuousOn
  rw [uIcc_of_le (by linarith)] at h1
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem lineH1_ftc (h : LineH1 f) (a b : ℝ) : f b - f a = ∫ x in a..b, deriv f x :=
  (h.ac a b).integral_deriv_eq_sub.symm

theorem lineH1_int (h : LineH1 f) (a b : ℝ) : IntervalIntegrable (deriv f) volume a b :=
  (h.ac a b).intervalIntegrable_deriv

theorem lineH1_sq (h : LineH1 f) (a b : ℝ) :
    IntervalIntegrable (fun x => deriv f x ^ 2) volume a b := h.deriv_sq.intervalIntegrable

/-! ### The trapezoid and the tent -/

/-- Equal to 1 on [1/8,7/8], zero outside (0,1), linear in between. -/
def trapezoid (y : ℝ) : ℝ := max 0 (min 1 (min (8*y) (8*(1-y))))

/-- A tent on [0,1/8]. -/
def tent (y : ℝ) : ℝ := max 0 (min y (1/8-y))

theorem trapezoid_one {y : ℝ} (hy : y ∈ Icc (1/8:ℝ) (7/8)) : trapezoid y = 1 := by
  rw [trapezoid, min_eq_left (le_min (by linarith [hy.1]) (by linarith [hy.2])),
    max_eq_right zero_le_one]

theorem trapezoid_mem (y : ℝ) : trapezoid y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem tent_zero {y : ℝ} (hy : 1/8 ≤ y) : tent y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem tent_nonneg (y : ℝ) : 0 ≤ tent y := le_max_left _ _

theorem lipschitz_mul (c : ℝ≥0) (d : ℝ) : LipschitzWith c fun y : ℝ => c*(y-d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
  rw [Real.dist_eq, Real.dist_eq, show (c:ℝ)*(x-d)-c*(y-d) = c*(x-y) by ring, abs_mul,
    abs_of_nonneg c.coe_nonneg]

theorem lipschitz_neg (c : ℝ≥0) (d : ℝ) : LipschitzWith c fun y : ℝ => c*(d-y) := by
  refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
  rw [Real.dist_eq, Real.dist_eq, show (c:ℝ)*(d-x)-c*(d-y) = c*(y-x) by ring, abs_mul,
    abs_of_nonneg c.coe_nonneg, abs_sub_comm]

theorem trapezoid_lipschitz : LipschitzWith 8 trapezoid := by
  have h1 := ((lipschitz_mul 8 0).min (lipschitz_neg 8 1)).const_min 1 |>.const_max 0
  rw [max_self] at h1
  have h2 : trapezoid = fun y : ℝ => max 0 (min 1 (min (((8:ℝ≥0):ℝ)*(y-0)) ((8:ℝ≥0)*(1-y)))) :=
    funext fun y => by rw [trapezoid, sub_zero]; rfl
  rw [h2]; exact h1

theorem tent_lipschitz : LipschitzWith 1 tent := by
  have h1 := ((lipschitz_mul 1 0).min (lipschitz_neg 1 (1/8))).const_max 0
  rw [max_self] at h1
  have h2 : tent = fun y : ℝ => max 0 (min (((1:ℝ≥0):ℝ)*(y-0)) ((1:ℝ≥0)*(1/8-y))) :=
    funext fun y => by rw [tent, sub_zero, NNReal.coe_one, one_mul, one_mul]
  rw [h2]; exact h1

theorem tent_mass : 0 < ∫ y in (0:ℝ)..1, tent y := by
  refine intervalIntegral.integral_pos zero_lt_one tent_lipschitz.continuous.continuousOn
    (fun y _ => tent_nonneg y) ⟨1/16, by constructor <;> norm_num, ?_⟩
  rw [tent]; exact lt_max_of_lt_right (lt_min (by norm_num) (by norm_num))

/-! ### The copy -/

theorem deriv_copy (f : ℝ → ℝ) (o W y : ℝ) :
    deriv (fun y => W*f (o+W*y)) y = W^2*deriv f (o+W*y) := by
  have h1 := deriv_comp_mul_left W (fun x => f (o+x)) y
  rw [deriv_const_mul_field, h1, deriv_comp_const_add, smul_eq_mul]; ring

theorem copy_integral (o : ℝ) {W : ℝ} (u : ℝ → ℝ) (a b : ℝ) :
    W * ∫ y in a..b, u (o+W*y) = ∫ x in o+W*a..o+W*b, u x := by
  have := intervalIntegral.smul_integral_comp_add_mul (a := a) (b := b) u W o
  rwa [smul_eq_mul] at this

theorem copy_integrable (o : ℝ) {W : ℝ} (hW : 0 < W) {u : ℝ → ℝ} (hu : Integrable u) :
    Integrable fun y => u (o+W*y) := by
  have h1 := (hu.comp_add_left o).comp_mul_left' hW.ne'
  exact h1

theorem copy_slope_int (h : LineH1 f) (o : ℝ) {W : ℝ} (hW : 0 < W) (a b : ℝ) :
    IntervalIntegrable (fun y => W^2*deriv f (o+W*y)) volume a b := by
  have h1 : IntervalIntegrable (fun y => (1:ℝ) + W^4*deriv f (o+W*y)^2) volume a b :=
    intervalIntegrable_const.add
      ((copy_integrable o hW h.deriv_sq).const_mul (W^4)).intervalIntegrable
  refine h1.mono_fun ?_ (Eventually.of_forall fun y => ?_)
  · exact (((measurable_deriv f).comp (by fun_prop : Measurable fun y : ℝ => o+W*y)).const_mul
      _).aestronglyMeasurable
  · dsimp only
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (W^2*deriv f (o+W*y)-1), sq_nonneg (W^2*deriv f (o+W*y)+1)]

theorem copy_ftc (h : LineH1 f) (o W a b : ℝ) :
    W*f (o+W*b) - W*f (o+W*a) = ∫ y in a..b, W^2*deriv f (o+W*y) := by
  rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, copy_integral, ← lineH1_ftc h]
  ring

theorem copy_ac (h : LineH1 f) (o : ℝ) {W : ℝ} (hW : 0 < W) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun y => W*f (o+W*y)) a b := by
  have h1 := (copy_slope_int h o hW a b).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => W*f (o+W*a)) a b :=
    ((LipschitzWith.const (W*f (o+W*a))).lipschitzOnWith).absolutelyContinuousOnInterval
  refine (h2.add h1).congr fun y _ => ?_
  have := copy_ftc h o W a y
  simp only [Pi.add_apply]
  linarith

/-- **The embedding.** No condition on the zeros or on the tails of f. -/
theorem exists_embed (h : LineH1 f) (o : ℝ) {W : ℝ} (hW : 0 < W) : ∃ φ γ : ℝ → ℝ, Dens φ γ ∧
    (∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) ∧
    ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y) := by
  let F : ℝ → ℝ := fun y => W*f (o+W*y)
  have hc := lineH1_cont h
  have hF : Continuous F := by fun_prop
  have hF0 (y) : 0 ≤ F y := mul_nonneg hW.le (h.density.nonneg _)
  have htr := trapezoid_lipschitz.continuous
  have hte := tent_lipschitz.continuous
  let I := ∫ y in (0:ℝ)..1, F y * trapezoid y
  have hI : I ≤ 1 := by
    have h1 : I ≤ ∫ y in (0:ℝ)..1, F y :=
      intervalIntegral.integral_mono_on zero_le_one ((hF.mul htr).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) fun y _ =>
          mul_le_of_le_one_right (hF0 y) (trapezoid_mem y).2
    refine h1.trans ?_
    simp only [F]
    rw [intervalIntegral.integral_const_mul, copy_integral,
      intervalIntegral.integral_of_le (by linarith)]
    refine le_of_le_of_eq ?_ h.density.total
    exact setIntegral_le_integral h.density.integrable (ae_of_all _ h.density.nonneg)
  let κ := (1-I)/∫ y in (0:ℝ)..1, tent y
  have hκ : 0 ≤ κ := div_nonneg (by linarith) tent_mass.le
  let φ : ℝ → ℝ := fun y => F y * trapezoid y + κ * tent y
  have hφ : Continuous φ := (hF.mul htr).add (continuous_const.mul hte)
  have hac (a b) : AbsolutelyContinuousOnInterval φ a b :=
    ((copy_ac h o hW a b).mul
      trapezoid_lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval).add
      (tent_lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval.const_mul κ)
  have hin {y : ℝ} (hy : y ∈ Icc (1/8:ℝ) (7/8)) : φ y = F y := by
    simp only [φ]; rw [trapezoid_one hy, tent_zero hy.1]; ring
  refine ⟨φ, deriv φ, ⟨hφ, fun y => ?_, fun a b => (hac a b).intervalIntegrable_deriv,
    fun a b => ?_, fun a b => (hac a b).integral_deriv_eq_sub.symm, ?_⟩, fun y hy => hin hy,
    fun y hy => ?_⟩
  · exact add_nonneg (mul_nonneg (hF0 y) (trapezoid_mem y).1) (mul_nonneg hκ (tent_nonneg y))
  · have hb : IntervalIntegrable (fun y => 3*(W^4*deriv f (o+W*y)^2 + 64*F y^2 + κ^2))
        volume a b := by
      refine ((((copy_integrable o hW h.deriv_sq).const_mul (W^4)).intervalIntegrable.add
        ?_).add intervalIntegrable_const).const_mul 3
      exact ((hF.pow 2).const_mul 64).intervalIntegrable _ _
    refine hb.mono_fun ((measurable_deriv φ).pow_const 2).aestronglyMeasurable ?_
    have h1 : ∀ᵐ y, y ∈ uIcc a b → DifferentiableAt ℝ F y :=
      (copy_ac h o hW a b).ae_differentiableAt
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [h1, trapezoid_lipschitz.ae_differentiableAt_real,
      tent_lipschitz.ae_differentiableAt_real] with y h1 h2 h3 hy
    have h1 := h1 (uIoc_subset_uIcc hy)
    have h4 : deriv φ y = W^2*deriv f (o+W*y) * trapezoid y + F y * deriv trapezoid y +
        κ * deriv tent y := by
      have := ((h1.hasDerivAt.mul h2.hasDerivAt).add (h3.hasDerivAt.const_mul κ)).deriv
      rw [← deriv_copy]
      exact this
    have h5 : |deriv trapezoid y| ≤ 8 := by
      have := norm_deriv_le_of_lipschitz (x₀ := y) trapezoid_lipschitz
      simpa using this
    have h6 : |deriv tent y| ≤ 1 := by
      have := norm_deriv_le_of_lipschitz (x₀ := y) tent_lipschitz
      simpa using this
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), h4]
    have h7 : (W^2*deriv f (o+W*y) * trapezoid y)^2 ≤ W^4*deriv f (o+W*y)^2 := by
      have h8 : trapezoid y ^ 2 ≤ 1 := pow_le_one₀ (trapezoid_mem y).1 (trapezoid_mem y).2
      calc _ = W^4*deriv f (o+W*y)^2*trapezoid y^2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h8
    have h8 : (F y * deriv trapezoid y)^2 ≤ 64*F y^2 := by
      have h9 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rw [sq_abs] at h9
      nlinarith [sq_nonneg (F y)]
    have h9 : (κ * deriv tent y)^2 ≤ κ^2 := by
      have h9 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs] at h9
      nlinarith [sq_nonneg κ]
    set p := W^2*deriv f (o+W*y) * trapezoid y
    set q := F y * deriv trapezoid y
    set r := κ * deriv tent y
    nlinarith [sq_nonneg (p-q), sq_nonneg (p-r), sq_nonneg (q-r)]
  · have h1 : (∫ y in (0:ℝ)..1, φ y) = I + ∫ y in (0:ℝ)..1, κ * tent y :=
      intervalIntegral.integral_add ((hF.mul htr).intervalIntegrable _ _)
        ((continuous_const.mul hte).intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const_mul, div_mul_cancel₀ _ tent_mass.ne']
    change I + (1-I) = 1
    ring
  · rw [← deriv_copy]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx using hin (Ioo_subset_Icc_self hx)

end OracleCount.LineRisk
