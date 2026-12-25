module

public import TameBins.ChainInterface
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One stationary bin with right end 1

The energy at the right end of the bin `[a,1)` is an analytic, strictly increasing function of `a`
that takes every real value. `root` is its inverse function. It is analytic, it tends to `0` at
`-∞`, and `log (root lam k e) / e` tends to `1 / (2 lam k)` there.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile

/-- The energy at the right end of the bin `[a,1)` with `k` observations. -/
def energyOne (lam k a : ℝ) : ℝ :=
  (k ^ 2 + 2 * k * lam * (Real.log a + 1 - a)) / (1 - a) ^ 2

/-- Scaling to the right end 1. -/
theorem energyR_scale (lam : ℝ) (c : ℕ) {t b : ℝ} (ht : 0 < t) (htb : t < b) :
    energyOne lam c (t / b) = b ^ 2 * energyR lam c t b := by
  have hb : 0 < b := ht.trans htb
  have h1 : b - t ≠ 0 := (sub_pos.2 htb).ne'
  have h2 : 1 - t / b = (b - t) / b := by field_simp
  have h3 : Real.log (b / t) = - Real.log (t / b) := by rw [← Real.log_inv, inv_div]
  unfold energyOne energyR level
  rw [h3, add_sub_assoc, h2]
  field_simp
  ring

/-- The jump of the energy between the two ends of a bin. -/
theorem energyL_eq (lam : ℝ) (c : ℕ) {t b : ℝ} (ht : 0 < t) (htb : t < b) :
    energyL lam c t b = energyR lam c t b + 2 * lam * c / (t * b) := by
  have hb : 0 < b := ht.trans htb
  have h1 : b - t ≠ 0 := (sub_pos.2 htb).ne'
  unfold energyL energyR
  field_simp
  ring

/-- `2 log (1/a) < 1/a - a` on `(0,1)`. -/
theorem two_log_lt {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : -(2 * Real.log a) < a⁻¹ - a := by
  have h := Real.self_lt_sinh_iff.2 (neg_pos.2 (Real.log_neg h0 h1))
  rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log h0] at h
  linarith

theorem energyOne_analyticAt (lam k : ℝ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    AnalyticAt ℝ (energyOne lam k) a := by
  have hl : AnalyticAt ℝ Real.log a := analyticAt_log h0
  have hd : (1 - a) ^ 2 ≠ 0 := pow_ne_zero _ (sub_pos.2 h1).ne'
  unfold energyOne
  fun_prop (disch := assumption)

theorem energyOne_deriv_pos {lam k : ℝ} (hl : 0 < lam) (hk : 0 < k) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) : 0 < deriv (energyOne lam k) a := by
  have hd : 0 < 1 - a := sub_pos.2 h1
  have hN : HasDerivAt (fun a => k ^ 2 + 2 * k * lam * (Real.log a + 1 - a))
      (2 * k * lam * (a⁻¹ - 1)) a :=
    ((((Real.hasDerivAt_log h0.ne').add_const 1).sub (hasDerivAt_id a)).const_mul _).const_add _
  have hD : HasDerivAt (fun a : ℝ => (1 - a) ^ 2) (-(2 * (1 - a))) a := by
    have := ((hasDerivAt_id a).const_sub 1).pow 2
    simpa using! this
  have h := (hN.div hD (pow_ne_zero 2 hd.ne')).deriv
  have h' : deriv (energyOne lam k) a = _ := h
  rw [h']
  have e : 2 * k * lam * (a⁻¹ - 1) * (1 - a) ^ 2 -
      (k ^ 2 + 2 * k * lam * (Real.log a + 1 - a)) * -(2 * (1 - a)) =
      2 * k * (1 - a) * (k + lam * (a⁻¹ - a + 2 * Real.log a)) := by
    field_simp
    ring
  rw [e]
  have := two_log_lt h0 h1
  have : 0 < a⁻¹ - a + 2 * Real.log a := by linarith
  positivity

theorem energyOne_strictMonoOn {lam k : ℝ} (hl : 0 < lam) (hk : 0 < k) :
    StrictMonoOn (energyOne lam k) (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ h => (energyOne_analyticAt lam k h.1 h.2).continuousAt.continuousWithinAt)
    (fun _ h => by rw [interior_Ioo] at h; exact energyOne_deriv_pos hl hk h.1 h.2)

theorem energyOne_surj {lam k : ℝ} (hl : 0 < lam) (hk : 0 < k) (e : ℝ) :
    ∃ a ∈ Ioo (0 : ℝ) 1, energyOne lam k a = e := by
  let N : ℝ → ℝ := fun a => k ^ 2 + 2 * k * lam * (Real.log a + 1 - a) - e * (1 - a) ^ 2
  let K : ℝ := 1 + (k ^ 2 + |e| + 1) / (2 * k * lam)
  have hK : 0 < K := by positivity
  have hx0 : 0 < Real.exp (-K) := Real.exp_pos _
  have hx1 : Real.exp (-K) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hK)
  have hc : ContinuousOn N (Icc (Real.exp (-K)) 1) := by
    have : ContinuousOn Real.log (Icc (Real.exp (-K)) 1) :=
      Real.continuousOn_log.mono fun x hx => (hx0.trans_le hx.1).ne'
    fun_prop
  have hlow : N (Real.exp (-K)) < 0 := by
    simp only [N, Real.log_exp]
    have e1 : 2 * k * lam * K = 2 * k * lam + (k ^ 2 + |e| + 1) := by
      simp only [K]; field_simp
    have e2 : 0 < 2 * k * lam * Real.exp (-K) := by positivity
    have e3 : -|e| ≤ e * (1 - Real.exp (-K)) ^ 2 := by
      have h1 : (1 - Real.exp (-K)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [neg_abs_le e, abs_nonneg e, sq_nonneg (1 - Real.exp (-K))]
    nlinarith
  have hhigh : 0 < N 1 := by simp only [N, Real.log_one]; nlinarith [pow_pos hk 2]
  obtain ⟨a, ha, h⟩ := intermediate_value_Ioo hx1.le hc ⟨hlow, hhigh⟩
  refine ⟨a, ⟨hx0.trans ha.1, ha.2⟩, ?_⟩
  have hd : 0 < 1 - a := sub_pos.2 ha.2
  unfold energyOne
  rw [div_eq_iff (by positivity)]
  simp only [N] at h
  linarith

/-- The left end of the bin with right end 1, `k` observations and energy `e` at 1. -/
def root (lam k e : ℝ) : ℝ := Function.invFunOn (energyOne lam k) (Ioo 0 1) e

section
variable {lam k : ℝ} (hl : 0 < lam) (hk : 0 < k)
include hl hk

theorem root_mem (e : ℝ) : root lam k e ∈ Ioo (0 : ℝ) 1 :=
  Function.invFunOn_mem (energyOne_surj hl hk e)

theorem energyOne_root (e : ℝ) : energyOne lam k (root lam k e) = e :=
  Function.invFunOn_eq (energyOne_surj hl hk e)

theorem root_unique {a e : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (h : energyOne lam k a = e) :
    root lam k e = a :=
  (energyOne_strictMonoOn hl hk).injOn (root_mem hl hk e) ha ((energyOne_root hl hk e).trans h.symm)

theorem root_analyticAt (e : ℝ) : AnalyticAt ℝ (root lam k) e := by
  have ha := root_mem hl hk e
  have hf := energyOne_analyticAt lam k ha.1 ha.2
  have hf' := (energyOne_deriv_pos hl hk ha.1 ha.2).ne'
  have h := hf.analyticAt_localInverse hf'
  have hr := HasStrictDerivAt.eventually_right_inverse hf.hasStrictDerivAt hf'
  have ht := HasStrictFDerivAt.localInverse_tendsto
    (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hf')
  have hm := ht.eventually (isOpen_Ioo.mem_nhds ha)
  rw [energyOne_root hl hk] at h hr hm
  refine h.congr ?_
  filter_upwards [hr, hm] with y h1 h2
  exact (root_unique hl hk h2 h1).symm

theorem root_tendsto : Tendsto (root lam k) atBot (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun x hx => .of_forall fun e => hx.trans (root_mem hl hk e).1, fun x hx => ?_⟩
  have hy : min x (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  filter_upwards [eventually_lt_atBot (energyOne lam k (min x (1 / 2)))] with e he
  rw [← energyOne_root hl hk e] at he
  exact (((energyOne_strictMonoOn hl hk).lt_iff_lt (root_mem hl hk e) hy).1 he).trans_le
    (min_le_left _ _)

/-- The equation for the root, without a denominator. -/
theorem root_eq (e : ℝ) : e * (1 - root lam k e) ^ 2 =
    k ^ 2 + 2 * k * lam * (Real.log (root lam k e) + 1 - root lam k e) := by
  have hd : 0 < 1 - root lam k e := sub_pos.2 (root_mem hl hk e).2
  have h := energyOne_root hl hk e
  unfold energyOne at h
  rw [div_eq_iff (by positivity)] at h
  exact h.symm

theorem log_root_div : Tendsto (fun e => Real.log (root lam k e) / e) atBot
    (𝓝 (1 / (2 * k * lam))) := by
  have h0 := root_tendsto hl hk
  have h1 : Tendsto (fun e => (1 - root lam k e) ^ 2 / (2 * k * lam) -
      (k / (2 * lam) + 1 - root lam k e) * e⁻¹) atBot
      (𝓝 ((1 - 0) ^ 2 / (2 * k * lam) - (k / (2 * lam) + 1 - 0) * 0)) :=
    (((h0.const_sub 1).pow 2).div_const _).sub ((h0.const_sub _).mul tendsto_inv_atBot_zero)
  have h2 : (1 - 0) ^ 2 / (2 * k * lam) - (k / (2 * lam) + 1 - 0) * 0 = 1 / (2 * k * lam) := by
    ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with e he
  have h := root_eq hl hk e
  have he' := he.ne
  field_simp
  linear_combination h

/-- The energy that the next bin sees, after scaling to its right end 1. -/
def next (lam k e : ℝ) : ℝ := root lam k e ^ 2 * e + 2 * lam * k * root lam k e

theorem next_analyticAt (e : ℝ) : AnalyticAt ℝ (next lam k) e := by
  have := root_analyticAt hl hk e
  unfold next
  fun_prop

theorem next_tendsto : Tendsto (next lam k) atBot (𝓝 0) := by
  have h0 := root_tendsto hl hk
  have hm : Tendsto (fun e => root lam k e * Real.log (root lam k e)) atBot (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).comp h0
    simpa using! this
  have h1 : Tendsto (fun e => (root lam k e * (root lam k e * k ^ 2 + 2 * k * lam *
      (root lam k e * Real.log (root lam k e) + root lam k e * (1 - root lam k e)))) /
      (1 - root lam k e) ^ 2 + 2 * lam * k * root lam k e) atBot
      (𝓝 ((0 * (0 * k ^ 2 + 2 * k * lam * (0 + 0 * (1 - 0)))) / (1 - 0) ^ 2 +
        2 * lam * k * 0)) :=
    ((h0.mul ((h0.mul_const _).add ((hm.add (h0.mul (h0.const_sub 1))).const_mul _))).div
      ((h0.const_sub 1).pow 2) (by norm_num)).add (h0.const_mul _)
  simp only [zero_mul, zero_div, mul_zero, add_zero] at h1
  refine h1.congr fun e => ?_
  have hd : 0 < 1 - root lam k e := sub_pos.2 (root_mem hl hk e).2
  unfold next
  congr 1
  rw [div_eq_iff (by positivity)]
  linear_combination -(root lam k e) ^ 2 * root_eq hl hk e

theorem next_zero_pos : 0 < next lam k 0 := by
  have := (root_mem hl hk 0).1
  unfold next
  rw [mul_zero, zero_add]
  positivity

end

end TameBins.Profile
