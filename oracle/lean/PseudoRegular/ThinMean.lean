module

public import PseudoRegular.ThinMeanSmooth
public import PseudoRegular.ThinStrict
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
variable {m n q : ℕ}

theorem thinGamma_nonneg (r : Bool) : 0 ≤ thinGamma r := by
  obtain ⟨hb,hr,_⟩ := thinGamma_strict
  cases r <;> linarith

theorem thinGamma_upper (r : Bool) : thinGamma r ≤ 31 := by
  have ht := (thinRate_tendsto canonical_brownian r).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact le_of_tendsto ht ((eventually_gt_atTop 0).mono fun n hn =>
    thinRate_upper canonical_brownian r hn)

private theorem mean_interpolate {E δ ε x : ℝ}
    (h : |E| ≤ δ) (hb : |E| ≤ 43*exp (-x^2/2)) (hε : 0 < ε)
    (hd : δ ≤ ε^2/(43*(exp 1)^2)) :
    |E| ≤ ε*exp (-|x|) := by
  have hx : exp (-x^2/2) ≤ (exp 1*exp (-|x|))^2 := by
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (exp_nonneg _) (exp_quarter x) 2)
    rw [← exp_natCast_mul]
    congr 1
    norm_num
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq]
  calc
    _ ≤ (ε^2/(43*(exp 1)^2))*(43*(exp 1*exp (-|x|))^2) :=
      mul_le_mul (h.trans hd) (hb.trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem thinMean_gamma_bound (h : IsBrownianReal W P) (r : Bool) (hn : 0 < n)
    (hm : 0 < m) (x : ℝ) :
    |thinMean r (m*n) x - thinGamma r * hat x| ≤
      28/√n + 64*(1+log m)/√m + |thinRate W P r n - thinGamma r| := by
  refine (abs_sub_le _ (thinRate W P r n * hat x) _).trans ?_
  refine add_le_add (thinMean_uniform h r hn hm x) ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (hat_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hat_le_one x)

theorem thinMean_gamma_tail (r : Bool) (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    |thinMean r (m*n) x - thinGamma r * hat x| ≤ 43*exp (-x^2/2) := by
  have he := mul_le_mul (thinGamma_upper r) (hat_le_sq x) (hat_nonneg x)
    (by norm_num : (0:ℝ) ≤ 31)
  have hb := thinMean_le r (Nat.mul_pos hm hn) x
  rw [Nat.cast_mul] at hb
  rw [abs_le]
  constructor <;> linarith [thinMean_nonneg r (show 0 < (m:ℝ)*n by positivity) x,
    mul_nonneg (thinGamma_nonneg r) (hat_nonneg x),exp_pos (-x^2/2)]

theorem log_sqrt_decay :
    Tendsto (fun n : ℕ => 64*(1+log n)/√n) atTop (𝓝 0) := by
  have hi := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).comp hi
  have hb := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_sqrt_atTop.comp hi)
  convert ((hb.add ha).const_mul 64) using 1
  · funext n
    simp only [Function.comp_apply,Real.sqrt_eq_rpow]
    ring
  · simp

/-- The local mean error tends uniformly to zero with an exponential
envelope on any family of integer rectangles with both sides divergent. -/
theorem thinMean_rect (r : Bool) {u v : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : ℝ,
      |thinMean r ((u k:ℝ)*v k) x - thinGamma r * hat x| ≤ ε*exp (-|x|) := by
  have hi := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := tendsto_const_nhds (x := (28:ℝ)) |>.div_atTop (tendsto_sqrt_atTop.comp (hi.comp hv))
  have h2 := log_sqrt_decay.comp hu
  have h3 := (((thinRate_tendsto canonical_brownian r).comp (hi.comp hv)).sub_const
    (thinGamma r)).abs
  have ht := (h1.add h2).add h3
  rw [zero_add,sub_self,abs_zero,zero_add] at ht
  have hδ : 0 < ε^2/(43*(exp 1)^2) := by positivity
  filter_upwards [hu.eventually (eventually_gt_atTop 0),hv.eventually (eventually_gt_atTop 0),
    ht.eventually_lt_const hδ] with k hku hkv hk x
  exact mean_interpolate (thinMean_gamma_bound canonical_brownian r hkv hku x)
    (thinMean_gamma_tail r hkv hku x) hε hk.le

/-- A common diverging mesh n² is admissible at every fixed positive
integer multiple q. -/
theorem thinMean_near (r : Bool) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |thinMean r ((q:ℝ)*n^2) x - thinGamma r * hat x| ≤ ε*exp (-|x|) := by
  have ht : Tendsto (fun n : ℕ => q*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  filter_upwards [thinMean_rect r ht tendsto_id hε] with n hn x
  simpa [Nat.cast_mul,sq,mul_assoc] using hn x

end OracleCount.PseudoRegular
