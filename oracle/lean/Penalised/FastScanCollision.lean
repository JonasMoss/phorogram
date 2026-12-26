module
public import Penalised.FastScanGrid
import Mathlib.Tactic

/-! A logarithmic exclusion distance makes the probability of even
one separated pair negligible compared to a single normal tail. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanGrid
open MeasureTheory ProbabilityTheory Real Filter Topology
open OracleCount.Penalised.Local ScanCover

def mesh (u : ℝ) := 1/(4*u^2)^2
def gapRate (u : ℝ) := 80 * log u / u^2
def gap (H u : ℝ) := 4 * H * gapRate u + 4 * mesh u

theorem rate_limit : Tendsto gapRate atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine ((h.const_mul 80).div_atTop tendsto_id).congr ?_
  intro x
  simp [gapRate,sq, div_eq_mul_inv,mul_assoc]

private theorem count_bound {u H : ℝ} (hu : 1 ≤ u) (hH : 0 ≤ H) :
    (Fintype.card (Index H (mesh u)) : ℝ) ≤ (16*H+1) * u^4 := by
  have hp : 0 < u := by linarith
  simp only [Index, Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have h := Nat.floor_le (show 0 ≤ H/mesh u by unfold mesh; positivity)
  have he : H/mesh u = H*(4*u^2)^2 := by unfold mesh; rw [one_div,div_inv_eq_mul]
  have h := h.trans_eq he
  linarith [one_le_pow₀ hu (n := 4)]

private theorem combined {u H p q : ℝ} (hu : 1 ≤ u) (hH : 0 ≤ H)
    (hp : p^2 = 1) (hq : q^2 = 1) (hd : gapRate u ≤ 1) :
    wiener.real (collision H u p q (gap H u)) ≤
      5 * ((16*H+1)*u^4)^4 * exp (-(u^2)/2 + 4 - gapRate u*u^2/4) := by
  have h : 0 < u := by linarith
  have hm : 0 < mesh u := by unfold mesh; positivity
  have hs : mesh u ≤ 1/4 := by
    unfold mesh
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hu (n := 2)])
  have ht : 4*u^2*√(mesh u) ≤ 1 := by
    rw [mesh,sqrt_div (by norm_num),sqrt_one,sqrt_sq (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  let N := (Fintype.card (Index H (mesh u)) : ℝ)
  have hn : 1 ≤ N := by
    simp [N,Index]
  have he := exp_le_exp.mpr (show -(2*u^2) ≤ -(u^2)/2 + 4 - gapRate u*u^2/4 by
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg u)])
  have hd' := pow_le_pow_left₀ (by unfold N; positivity : 0 ≤ N) (count_bound hu hH) 4
  have ht' : N ≤ ((16*H+1)*u^4)^4 := (le_self_pow₀ hn (by decide : 4 ≠ 0)).trans hd'
  refine (collision_bound hm hs h ht hp hq hd H).trans ?_
  refine (add_le_add (mul_le_mul ht' (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)) (mul_le_mul_of_nonneg_right hd' (exp_pos _).le)).trans_eq ?_
  ring

theorem collision_limit {H p q : ℝ} (hH : 0 ≤ H) (hp : p^2 = 1) (hq : q^2 = 1) :
    Tendsto (fun u => wiener.real (collision H u p q (gap H u)) / prefactor u)
      atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := 5*(16*H+1)^4*exp 4*√(2*π))).div_atTop
    (tendsto_pow_atTop (by decide : 3 ≠ 0) (α := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact div_nonneg measureReal_nonneg (prefactor_pos hu).le
  filter_upwards [eventually_ge_atTop (1:ℝ),
    rate_limit.eventually (gt_mem_nhds zero_lt_one)] with u hu hd
  have h : 0 < u := by linarith
  refine (div_le_div_of_nonneg_right (combined hu hH hp hq hd.le)
    (prefactor_pos h).le).trans_eq ?_
  have he : exp (gapRate u * u^2 / 4) = u^20 := by
    rw [show gapRate u*u^2/4 = (20:ℕ)*log u by unfold gapRate; push_cast; field_simp; ring,
      exp_natCast_mul,exp_log h]
  rw [exp_sub,he,exp_add,prefactor]
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanGrid
