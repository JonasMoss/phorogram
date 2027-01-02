module
public import Penalised.FastWienerFloor
import Mathlib.Tactic

/-! Stability of the cubic, noise and trapezoid terms under endpoint rounding. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerPerturb
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor
open scoped Classical

variable {a b l r u v M δ : ℝ}

theorem cubic_diff (hl : l ∈ Icc (1/2:ℝ) 2) (hr : r ∈ Icc (1/2:ℝ) 2)
    (hh : |l-r| ≤ δ) : |l^3/2-r^3/2| ≤ 6*δ := by
  have hp : 0 < l := by linarith [hl.1]
  have hq : 0 < r := by linarith [hr.1]
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans hh
  rw [show l^3/2-r^3/2 = (l-r)*((l^2+l*r+r^2)/2) by ring,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (l^2+l*r+r^2)/2),mul_comm (6:ℝ)]
  exact mul_le_mul hh (by nlinarith [hl.2,hr.2,mul_le_mul hl.2 hr.2 hq.le (by norm_num)])
    (by positivity) h₀

theorem square_diff (hl : l ∈ Icc (1/2:ℝ) 2) (hr : r ∈ Icc (1/2:ℝ) 2)
    (hh : |l-r| ≤ δ) (hu : |u| ≤ 2*M) (hv : |v| ≤ 2*M) (hw : |u-v| ≤ 2*δ) :
    |u^2/l-v^2/r| ≤ 16*δ*M + 16*δ*M^2 := by
  have hp : 0 < l := by linarith [hl.1]
  have hq : 0 < r := by linarith [hr.1]
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans hh
  have hm : 0 ≤ M := by linarith [(abs_nonneg _).trans hu]
  have he : u^2/l-v^2/r = (u-v)*(u+v)/l + (r-l)*v^2/(l*r) := by field_simp; ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp]
    have ha := (abs_add_le u v).trans (add_le_add hu hv)
    linarith only [mul_le_mul hw ha (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hl.1 (by positivity : 0 ≤ δ*M)]
  rw [abs_div,abs_mul,abs_of_pos (mul_pos hp hq),div_le_iff₀ (mul_pos hp hq),
    abs_of_nonneg (sq_nonneg v),abs_sub_comm r]
  have ha := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at ha
  linarith only [mul_le_mul hh ha (sq_nonneg _) h₀,
    mul_le_mul_of_nonneg_right (mul_le_mul hl.1 hr.1 (by norm_num) hp.le)
      (by positivity : 0 ≤ δ*M^2)]

theorem trap_diff (hl : l ∈ Icc (1/2:ℝ) 2)
    (hh : |l-r| ≤ δ) (hv : |v| ≤ 2*M) (hw : |u-v| ≤ 2*δ) :
    |l*u/2-r*v/2| ≤ 2*δ+δ*M := by
  have hp : 0 < l := by linarith [hl.1]
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans hh
  rw [show l*u/2-r*v/2 = l/2*(u-v)+(l-r)*(v/2) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by positivity : 0 < l/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hl.2])).trans hw
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hh (by linarith) (by positivity) h₀

theorem area_diff (W : Path) (c : ℝ) (ha : a ≤ l) (hb : b ≤ r)
    (ha' : l-a ≤ δ) (hb' : r-b ≤ δ)
    (h : ∀ x ∈ Icc a r, |W x-c| ≤ M) (hl : l ≤ r) (hr : a ≤ b) :
    |((∫ x in a..b, W x)-(b-a)*c) - ((∫ x in l..r, W x)-(r-l)*c)| ≤ 2*δ*M := by
  have h₀ : 0 ≤ M := (abs_nonneg _).trans (h a ⟨le_rfl,ha.trans hl⟩)
  have h₁ := integral_bound W c ha (fun _ hx => h _ ⟨hx.1,hx.2.trans hl⟩)
  have h₂ := integral_bound W c hb (fun _ hx => h _ ⟨hr.trans hx.1,hx.2⟩)
  have ha₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (W.continuous.intervalIntegrable a l) (W.continuous.intervalIntegrable l r)
  have ha₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (W.continuous.intervalIntegrable a b) (W.continuous.intervalIntegrable b r)
  exact abs_le.mpr (by constructor <;> linarith only [ha₁,ha₂,abs_le.mp h₁,abs_le.mp h₂,
    mul_le_mul_of_nonneg_right ha' h₀,mul_le_mul_of_nonneg_right hb' h₀])

end OracleCount.Penalised.Extreme.Fast.WienerPerturb
