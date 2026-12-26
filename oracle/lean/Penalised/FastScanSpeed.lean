module
public import Penalised.FastScanSampleRate
public import Penalised.FastScanObserved
import Mathlib.Tactic

/-! Uniform numerical tolerances. The same tolerance works for the
long and short approximation on every tile of a smooth piece. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSpeed
open MeasureTheory Set Filter Topology Real ScanSampleRate ScanBlocks

def relative (n : ℕ) (L h K : ℝ) := K*√L/√((n:ℝ)*h)
def height (n : ℕ) (L w K : ℝ) := K*√L/√((n:ℝ)*w)
def empirical (n : ℕ) (w K : ℝ) := K*log n/√((n:ℝ)*w)

/-- v controls the derivative variation, u the combined error of the
frozen clock, mesh slope and drift, d the mesh oscillation. -/
def allowance (n : ℕ) (L h w β K : ℝ) :=
  let v := h^β
  let u := relative n L h 1 + h + 1/L^3
  let d := 1/L
  K * (empirical n w 1 + √L*(v+u) + d)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L h w : ι → ℝ} {β : ℝ}

theorem relative_limit (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => relative (n i) (L i) (h i) K * L i) l (𝓝 0) := by
  have ha := (r.div_sqrt_count (1/2+1)).const_mul K
  rw [mul_zero] at ha
  refine ha.congr' ?_
  filter_upwards [r.level.eventually (eventually_gt_atTop 0)] with i hi
  rw [rpow_add hi,rpow_one,← sqrt_eq_rpow,relative]
  ring

theorem height_limit (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => height (n i) (L i) (w i) K * L i) l (𝓝 0) := by
  have ha := r.level_error.const_mul K
  rw [mul_zero] at ha
  exact ha.congr fun i => by unfold height; ring

theorem empirical_limit (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => √(L i)*empirical (n i) (w i) K) l (𝓝 0) := by
  have ha := r.log_error.const_mul K
  rw [mul_zero] at ha
  exact ha.congr fun i => by unfold empirical; ring


theorem allowance_limit (r : Regime l n L h w) (hβ : 0 < β) (K : ℝ) :
    Tendsto (fun i => √(L i)*allowance (n i) (L i) (h i) (w i) β K) l (𝓝 0) := by
  have hv := r.h_pow hβ 1
  have hh := r.h_pow zero_lt_one 1
  simp only [rpow_one] at hv hh
  have hu := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp r.level).inv_tendsto_atTop
  have hd := (tendsto_sqrt_atTop.comp r.level).inv_tendsto_atTop
  have ha := (((empirical_limit r 1).add (hv.add (((relative_limit r 1).add hh).add hu))).add
    hd).const_mul K
  simp only [add_zero,mul_zero] at ha
  refine ha.congr' ?_
  filter_upwards [r.level.eventually (eventually_gt_atTop 0)] with i hi
  have hp := sqrt_pos.mpr hi
  have he : (√(L i))⁻¹ = √(L i)/L i := by
    rw [eq_div_iff hi.ne']
    calc
      _ = (√(L i))⁻¹ * (√(L i) * √(L i)) := by rw [← sq,sq_sqrt hi.le]
      _ = _ := inv_mul_cancel_left₀ hp.ne' _
  simp only [Pi.inv_apply,Function.comp_apply]
  rw [he,allowance,mul_left_comm (√(L i)) K,mul_add (√(L i)),mul_add (√(L i)),
    ← mul_assoc (√(L i)) (√(L i)),← sq,sq_sqrt hi.le]
  rw [show (L i ^ 2)⁻¹ = L i * (1 / L i ^ 3) by field_simp]
  ring

theorem allowance_nonneg {n : ℕ} {L h w K : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hk : 0 ≤ K) (β : ℝ) : 0 ≤ allowance n L h w β K := by
  have := log_natCast_nonneg n
  dsimp only [allowance,empirical,relative]
  positivity


theorem relative_zero (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => relative (n i) (L i) (h i) K) l (𝓝 0) := by
  refine ((relative_limit r K).div_atTop r.level).congr' ?_
  filter_upwards [r.level.eventually (eventually_gt_atTop 0)]
    with i hi using mul_div_cancel_right₀ _ hi.ne'

theorem height_zero (r : Regime l n L h w) (K : ℝ) :
    Tendsto (fun i => height (n i) (L i) (w i) K) l (𝓝 0) := by
  refine ((height_limit r K).div_atTop r.level).congr' ?_
  filter_upwards [r.level.eventually (eventually_gt_atTop 0)]
    with i hi using mul_div_cancel_right₀ _ hi.ne'

theorem allowance_zero (r : Regime l n L h w) (hβ : 0 < β) (K : ℝ) :
    Tendsto (fun i => allowance (n i) (L i) (h i) (w i) β K) l (𝓝 0) := by
  refine ((allowance_limit r hβ K).div_atTop (tendsto_sqrt_atTop.comp r.level)).congr' ?_
  filter_upwards [r.level.eventually (eventually_gt_atTop 0)]
    with i hi using mul_div_cancel_left₀ _ (sqrt_pos.mpr hi).ne'

end OracleCount.Penalised.Extreme.Fast.ScanSpeed
