module

public import RegularSecond.LineSpline.Error
public import RegularSecond.LineFormula.Bias

/-! # The bias and the risk near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (saw wav)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C : ℝ} {m n : ℕ}

/-- The constant in the expansion of the bias. -/
def bc (v : ℝ → ℝ) (C : ℝ) : ℝ := 4 * √(2 * C) * √(∫ x, v x ^ 2)

/-- **The bias** $\|f'\|^2/(12m^2)+O(m^{-5/2})$. -/
theorem bias_near (D : Dens U f v C) (hm : 0 < m) :
    |bias f (1 / m) 0 - (∫ x, v x ^ 2) / (12 * m ^ 2)| ≤ bc v C * (1 / ((m:ℝ) ^ 2 * √m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh : (0:ℝ) < 1 / m := by positivity
  have hm1 : (1:ℝ) / m ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hm
  have hv := D.mod.sq
  have h1 := bil D.h1 D.h1 D.dom hm
  have h2 := sq_wave hm hv
  have h3 := dev_norm D.mod D.dom hh hm1
  have e1 : ∫ x, dev f (1 / m) x * dev f (1 / m) x = bias f (1 / m) 0 := by
    rw [bias]; congr 1; ext x; simp only [dev]; ring
  have i1 := int3 hv hv m
  have e2 : ∫ x, v x * v x * saw (m * x) = (∫ x, v x * v x * wav (m * x)) + (∫ x, v x ^ 2) / 12 := by
    rw [← integral_div, ← integral_add i1 (hv.integrable_sq.div_const 12)]
    congr 1; ext x; simp only [wav]; ring
  rw [e1, e2] at h1
  set w := ∫ x, v x * v x * wav (m * x)
  set A := ∫ x, v x ^ 2
  set s := √(∫ x, dev v (1 / m) x ^ 2)
  have e3 : bias f (1 / m) 0 - A / (12 * m ^ 2) =
      (bias f (1 / m) 0 - 1 / m ^ 2 * (w + A / 12)) + 1 / m ^ 2 * w := by field_simp; ring
  have h4 : s ≤ √(2 * C) * (1 / √m) := by
    refine h3.trans_eq ?_
    rw [sqrt_mul (by have := D.mod.pos; positivity), sqrt_div zero_le_one, sqrt_one]
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ) ^ 2)]
  have h5 : 1 / (m:ℝ) ^ 2 * |w| ≤ 1 / m ^ 2 * (2 * s * √A) := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ 4 / (m:ℝ) ^ 2 * (s * √A) := by
        refine (add_le_add h1 h5).trans_eq ?_; ring
    _ ≤ 4 / (m:ℝ) ^ 2 * (√(2 * C) * (1 / √m) * √A) := by gcongr
    _ = 4 * √(2 * C) * √A * (1 / ((m:ℝ) ^ 2 * √m)) := by field_simp

theorem bc_nonneg : 0 ≤ bc v C := by unfold bc; positivity

/-- **The risk.** -/
theorem risk_near (D : Dens U f v C) (hm : 0 < m) (hn : 0 < n) :
    |riskAt f n m - smoothRisk (pr v) n m| ≤
      (bc v C + (∫ x, f x ^ 2) + 1) * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (0:ℝ) < 1 / m := by positivity
  have h1 := bias_near D hm
  have h2 := integral_avg_sq_le (a := 0) hh D.h1.sq
  have h0 : 0 ≤ ∫ x, avg f (1 / m) 0 x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [riskAt, risk_eq_weak' D.weak hh hn, smoothRisk, pr_energy]
  set q := ∫ x, avg f (1 / m) 0 x ^ 2
  set R := ∫ x, f x ^ 2
  set A := ∫ x, v x ^ 2
  have e : bias f (1 / m) 0 + 1 / (n * (1 / m)) - q / n - (m / n + A / (12 * m ^ 2)) =
      (bias f (1 / m) 0 - A / (12 * m ^ 2)) - q / n := by field_simp; ring
  rw [e]
  have h3 : |q / n| ≤ R * (1 / n) := by
    rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]; gcongr
  have p1 : (0:ℝ) ≤ 1 / ((m:ℝ) ^ 2 * √m) := by positivity
  have p2 : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
  have p3 := bc_nonneg (v := v) (C := C)
  have p4 : 0 ≤ R := h0.trans h2
  have := abs_sub (bias f (1 / m) 0 - A / (12 * m ^ 2)) (q / n)
  nlinarith [mul_nonneg p4 p1, mul_nonneg p3 p2]

/-- A crude lower bound from some m on. -/
theorem bias_ge (D : Dens U f v C) : ∃ r : ℕ, 0 < r ∧ ∀ m, r ≤ m →
    3 / 4 * ((∫ x, v x ^ 2) / (12 * m ^ 2)) ≤ bias f (1 / m) 0 := by
  have hA : 0 < ∫ x, v x ^ 2 := by have := D.energy_pos; rwa [pr_energy] at this
  set A := ∫ x, v x ^ 2
  refine ⟨⌈(48 * bc v C / A) ^ 2⌉₊ + 1, by omega, fun m hm => ?_⟩
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have h1 : 48 * bc v C / A ≤ √m := by
    refine le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (Nat.le_succ _).trans hm
  rw [div_le_iff₀ hA] at h1
  have h2 := (abs_le.mp (bias_near D hm0)).1
  have h3 : bc v C * (1 / ((m:ℝ) ^ 2 * √m)) ≤ 1 / 4 * (A / (12 * m ^ 2)) := by
    rw [mul_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (m:ℝ) ^ 2 := by positivity
    calc _ = (48 * bc v C) * m ^ 2 := by ring
      _ ≤ √m * A * m ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- For every m: merging bins raises the bias. -/
theorem bias_all (D : Dens U f v C) : ∃ c > (0:ℝ), ∀ m : ℕ, 0 < m → c / m ^ 2 ≤ bias f (1 / m) 0 := by
  obtain ⟨r, hr, h⟩ := bias_ge D
  have hA : 0 < ∫ x, v x ^ 2 := by have := D.energy_pos; rwa [pr_energy] at this
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨3 / 4 * ((∫ x, v x ^ 2) / (12 * r ^ 2)), by positivity, fun m hm => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := h (r * m) (Nat.le_mul_of_pos_right r hm)
  have h2 := LineFormula.bias_merge (a := 0) (h := 1 / ((r * m : ℕ) : ℝ)) (by push_cast; positivity)
    D.h1.sq D.integrable hr
  have e : (r:ℝ) * (1 / ((r * m : ℕ) : ℝ)) = 1 / m := by push_cast; field_simp
  rw [e] at h2
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  push_cast; field_simp

end OracleCount.RegularSecond.LineSpline
