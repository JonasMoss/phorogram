module
public import HistogramAIC.Gaussian
import Mathlib.Tactic

/-! Uniform perturbation bounds, including the bridge term and fitted heights. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

open HaarRisk

private theorem bridge {m e : ℝ} (hm : 0 < m) (he : 0 < e) (t : Cut) (z : ℝ) :
    |time m (x t) * (z / √m)| ≤ e * d m (x t)^2 / 4 + 4/(m*e) * z^2 := by
  have h : |time m (x t)| ≤ 2 * |d m (x t)| := by
    rw [time_eq,abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;>
      linarith [(limits t).1,(limits t).2])) (abs_nonneg _)
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
  have hz : |z / √m| ^ 2 = z^2 / m := by rw [sq_abs,div_pow,Real.sq_sqrt hm.le]
  have hsq := sq_nonneg (e * |d m (x t)| - 4 * |z / √m|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,hz] at hsq
  apply le_of_mul_le_mul_left _ he
  have heq : e * (4/(m*e)*z^2) = 4*(z^2/m) := by field_simp
  rw [mul_add e _ (4/(m*e)*z^2),heq]
  linarith only [hsq]

def remainder [NeZero n] (e : ℝ) (X : Fin n → ℝ) (D Z : ℝ) :=
  let m := widthScale n
  (m*m/n * D)^2/e + e + 4/(m*e)*Z^2 + (200*m^2)*discrepancy linearLaw X ^ 2

private theorem increment {m e K Z : ℝ} (hm : 0 < m) (he : 0 < e)
    {X : Fin n → ℝ} {Y : ℝ → ℝ}
    (h : ∀ t : Cut, |m * (m * err X t - (Y (x t) - Z / √m * F (x t)))| ≤ K)
    (t : Cut) :
    |m^2 * (err X mid - err X t) - field m Y t| ≤
      K^2/e + e + e*d m (x t)^2/4 + 4/(m*e)*Z^2 := by
  have h0 := abs_le.mp (h mid)
  rw [x_mid] at h0
  have h1 := abs_le.mp (h t)
  have h2 := abs_le.mp (bridge hm he t Z)
  unfold time at h2
  have hk : 2*K ≤ K^2/e + e := by
    rw [← sub_le_iff_le_add, le_div_iff₀ he]
    nlinarith [sq_nonneg (K-e)]
  unfold field
  rw [abs_le]
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,hk]

theorem sandwich [NeZero n] {q e D Z : ℝ} (hq : |q| ≤ 1/2) (he : 0 < e)
    {X : Fin n → ℝ} {Y : ℝ → ℝ}
    (h : ∀ u ∈ Icc (0:ℝ) 1,
      |widthScale n * (leftCDF X u - prim (ext density) u) -
      (Y u - Z / √(widthScale n) * prim (ext density) u)| ≤ widthScale n / n * D)
    (t : Cut) :
    let m := widthScale n
    G m (1+q+e) (field m Y) t - remainder e X D Z ≤ profit q X t ∧
    profit q X t ≤ G m (1+q-e) (field m Y) t + remainder e X D Z := by
  let m := widthScale n
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  have hd (j : Cut) : |m * (m * err X j - (Y (x j) - Z / √m * F (x j)))| ≤ m*m/n * D := by
    have hj := h (x j) (x01 j)
    rw [prim_linear (x01 j)] at hj
    rw [abs_mul,abs_of_pos hm,show m*m/n * D = m*(m/n*D) by ring]
    exact mul_le_mul_of_nonneg_left hj hm.le
  have hi := abs_le.mp (increment hm he hd t)
  have hh : m^2*((1-q) * height X t) ≤ (200*m^2)*discrepancy linearLaw X ^ 2 := by
    have h1 : 1-q ≤ 2 := by linarith [(abs_le.mp hq).1]
    have h2 : err X t ^ 2 ≤ discrepancy linearLaw X ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (err_le X t) 2
    rw [show (200*m^2)*discrepancy linearLaw X ^ 2 =
      m^2*(2*(100*discrepancy linearLaw X ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1
      ((height_le X t).trans (by gcongr)) (height_pos X t) (by norm_num)) (sq_nonneg _)
  have h0 : 0 ≤ m^2*((1-q)*height X t) := mul_nonneg (sq_nonneg _)
    (mul_nonneg (by linarith [(abs_le.mp hq).2]) (height_pos X t))
  have h3 : 0 ≤ (200*m^2)*discrepancy linearLaw X ^ 2 := by positivity
  have hz : field m Y mid = 0 := by simp [field]
  dsimp only [G,profit,gain,risk,remainder,drift]
  unfold m at *
  rw [hz]
  unfold d at *
  constructor <;> linarith only [hi.1,hi.2,hh,h0,h3]

end OracleCount.HistogramAIC.Linear
