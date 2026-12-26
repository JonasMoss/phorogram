module

public import PseudoRegular.ThinMeanTile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d N : ℝ}

open PriceLimit

variable {m n : ℕ}

theorem thinRate_upper (h : IsBrownianReal W P) (r : Bool) (hn : 0 < n) :
    thinRate W P r n ≤ 31 := by
  rw [← thinMean_integral h r (by positivity : (0:ℝ) < n)]
  have ht := integral_mono (thinMean_integrable r hn)
    (gauss_exp_integrable.const_mul 12) (thinMean_le r hn)
  rw [integral_const_mul,gauss_exp_integral] at ht
  have hs : √(2*π) ≤ 31/12 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  linarith

theorem hat_sum_normal (hm : 0 < m) (x : ℝ) :
    √m * hat x = ∑ i ∈ Finset.range m,
      ∫ z, hat (√m*x+√i*z) ∂gaussianReal 0 1 := by
  have hs : 0 < √(m:ℝ) := by positivity
  have hu := hat_walk one_pos Nat.one_pos m (√m*x)
  simp only [Nat.cast_one,mul_one,Real.sqrt_one,one_mul,div_one,
    mul_div_cancel_left₀ _ hs.ne'] at hu
  rw [← hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using start_law one_pos Nat.one_pos hat_continuous.measurable i (√m*x)

/-- Cancelling the integrated rate gives a zero-mass error profile.
Convolution with the Gaussian starting heights costs only a harmonic sum. -/
theorem thinMean_smooth (h : IsBrownianReal W P) (r : Bool) (hn : 0 < n) (hm : 0 < m)
    (x : ℝ) :
    |(∑ i ∈ Finset.range m, ∫ z, thinMean r n (√m*x+√i*z) ∂gaussianReal 0 1) -
      thinRate W P r n * (√m * hat x)| ≤ 64*(1+log m) := by
  let a := thinRate W P r n
  let ψ (t : ℝ) := thinMean r n t - a*hat t
  have hn' : 0 < (n:ℝ) := by positivity
  have ha : 0 ≤ a := thinRate_nonneg h r hn'
  have ha' : a ≤ 31 := thinRate_upper h r hn
  have hi : Integrable ψ := (thinMean_integrable r hn).sub (hat_integrable.const_mul a)
  have h0 : ∫ t, ψ t = 0 := by
    unfold ψ
    rw [integral_sub (thinMean_integrable r hn) (hat_integrable.const_mul a),integral_const_mul,
      hat_integral,mul_one,thinMean_integral h r hn',show a = thinRate W P r n from rfl,sub_self]
  have hb (t : ℝ) : |ψ t| ≤ 43 * exp (-t^2/2) := by
    have he := mul_le_mul ha' (hat_le_sq t) (hat_nonneg t) (by norm_num : (0:ℝ) ≤ 31)
    unfold ψ
    rw [abs_le]
    constructor <;> linarith [thinMean_nonneg r hn' t,thinMean_le r hn t,
      mul_nonneg ha (hat_nonneg t),exp_pos (-t^2/2)]
  have hm1 : ∀ t, |thinMean r n t| ≤ 12 * exp (-t^2/2) := fun t => by
    rw [abs_of_nonneg (thinMean_nonneg r hn' _)]
    exact thinMean_le r hn _
  have hm2 : ∀ t, |hat t| ≤ 1 * exp (-t^2/2) := fun t => by
    rw [abs_of_nonneg (hat_nonneg _),one_mul]
    exact hat_le_sq t
  rw [hat_sum_normal hm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (le_of_eq ?_).trans (smooth_sum hi h0 hb hm (√m*x))
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ψ
  rw [integral_sub (comp_integrable (thinMean_meas r hn') hm1 (by norm_num) _ _)
    ((comp_integrable hat_continuous.measurable hm2 (by norm_num) _ _).const_mul a),integral_const_mul]

/-- Error before interpolation with the Gaussian envelope. -/
theorem thinMean_uniform (h : IsBrownianReal W P) (r : Bool) (hn : 0 < n) (hm : 0 < m)
    (x : ℝ) :
    |thinMean r (m*n) x - thinRate W P r n * hat x| ≤
      28/√n + 64*(1+log m)/√m := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have ht := thinMean_tile r hm hn' x
  have hs := mul_le_mul_of_nonneg_left (thinMean_smooth h r hn hm x) (sqrt_nonneg (n:ℝ))
  rw [Real.sqrt_mul hm'.le,abs_le] at ht
  rw [← abs_of_nonneg (sqrt_nonneg (n:ℝ))] at hs
  rw [← abs_mul,abs_of_nonneg (sqrt_nonneg (n:ℝ)),abs_le] at hs
  refine le_of_mul_le_mul_left ?_ (show 0 < √(m:ℝ)*√n by positivity)
  rw [← abs_of_pos (show 0 < √(m:ℝ)*√n by positivity),← abs_mul,abs_of_pos
    (show 0 < √(m:ℝ)*√n by positivity),abs_le]
  rw [show √(m:ℝ)*√n*(28/√n+64*(1+log m)/√m) =
      28*√m + √n*(64*(1+log m)) by field_simp]
  constructor <;> linarith

end OracleCount.PseudoRegular
