module
public import Penalised.FastPressureGaussian
import Mathlib.Tactic

/-! Differentiate the scale density and dominate locally by a wider normal density, in every finite dimension. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureDominated
open Real MeasureTheory Set Filter Topology MarkedBase PressureGaussian
open scoped Classical

variable {m : ℕ} {a t M : ℝ}

def dx (t : ℝ) (x : Vec m) := pdf t x * ((PressureGaussian.energy x / t^2 - m) / t)

theorem derivative (ht : 0 < t) (x : Vec m) :
    HasDerivAt (fun u => pdf u x) (dx t x) t := by
  have hp : HasDerivAt (fun u : ℝ => (u^m)⁻¹) (-(m:ℝ)*(t^m)⁻¹/t) t := by
    convert ((hasDerivAt_id' t).pow m).inv (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply]
    cases m with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp
  have he : HasDerivAt (fun u : ℝ => -(PressureGaussian.energy x/u^2)/2) (PressureGaussian.energy x/t^3) t := by
    convert (((hasDerivAt_const t (PressureGaussian.energy x)).div ((hasDerivAt_id' t).pow 2)
      (by simp only [Pi.pow_apply]; positivity)).neg.div_const 2) using 1
    simp only [Pi.pow_apply]
    norm_num
    field_simp
  convert (hp.mul_const (coeff m)).mul he.exp using 1
  all_goals try rfl
  unfold dx PressureGaussian.pdf
  field_simp
  ring

theorem tail {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    exp (-b/2) * |b - m| ≤ (4 + m) * exp (-b/4) := by
  have h₁ : |b - m| ≤ (4 + m)*exp (b/4) := by
    have hh := add_one_le_exp (b/4)
    have h₂ := mul_le_mul_of_nonneg_left (one_le_exp (show 0 ≤ b/4 by positivity))
      (Nat.cast_nonneg (α := ℝ) m)
    exact abs_le.mpr (by constructor <;> linarith)
  refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,show -b/2 + b/4 = -b/4 by ring]

def factor (m : ℕ) (a : ℝ) := ((a/2)^m)⁻¹ * (4 + m) / (a/2) * (4*a)^m

theorem dominate (ha : 0 < a) (ht : t ∈ Ioo (a/2) (2*a)) (x : Vec m) :
    |dx t x| ≤ factor m a * pdf (4*a) x := by
  have ht' := (half_pos ha).trans ht.1
  have hb : 0 ≤ PressureGaussian.energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ coeff m := by unfold coeff; positivity
  have hi : exp (-(PressureGaussian.energy x/t^2)/4) ≤ exp (-(PressureGaussian.energy x/(4*a)^2)/2) := by
    rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le ht.2.le 2) hb,
      mul_nonneg hb (sq_nonneg a)]
  rw [dx,abs_mul,abs_of_pos (PressureGaussian.positive _ ht' _),abs_div,abs_of_pos ht']
  unfold PressureGaussian.pdf factor
  calc
    _ = (t^m)⁻¹ * coeff m * (exp (-(PressureGaussian.energy x/t^2)/2) * |PressureGaussian.energy x/t^2 - m|) / t := by ring
    _ ≤ ((a/2)^m)⁻¹ * coeff m * ((4 + m) * exp (-(PressureGaussian.energy x/(4*a)^2)/2)) / (a/2) := by
      have h := (tail (show 0 ≤ PressureGaussian.energy x/t^2 by positivity) m).trans
        (mul_le_mul_of_nonneg_left hi (by positivity))
      have hw := ht.1.le
      gcongr
    _ = _ := by field_simp

end OracleCount.Penalised.Extreme.Fast.PressureDominated
