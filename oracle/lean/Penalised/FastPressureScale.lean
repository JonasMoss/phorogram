module
public import Penalised.FastPressureCount
import Mathlib.Tactic

/-! From the finite experiment in response-tubes.md to the unit increment condition. All counts here are expectations per unit length. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureScale
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureTuple PressureDilation PressureWindow LongResponse PressureCount
open scoped Classical

variable {R : Pool} {C : ℝ → ℝ → ℝ} {p : ℝ}

def ScaleSmall (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ p in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
    DifferentiableAt ℝ (C p) t ∧ |t * deriv (C p) t| ≤ ε

def Endpoints (R : Pool) (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ p in atTop, ∃ s r,
    Trial R s (pos (p+2)) (pos p^4) ∧ Trial R r (pos (p-1)) (pos p^4) ∧
    N s = C p (pos (p+2)) ∧ N r = C p (pos (p-1))

theorem small_counts (h : ScaleSmall C) :
    Tendsto (fun p => p * |C p (pos (p-1)) - C p (pos (p+2))|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (4:ℝ),h (ε/24) (by positivity)] with p hp ht
  have h₀ : 0 < p := by linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  obtain ⟨ha,hab,hbc,hcd,_,hac,hd,_⟩ := PressureWindow.window hp
  have had := hab.trans (hbc.trans hcd)
  obtain ⟨x,hx,heq⟩ := exists_deriv_eq_slope (C p) had
    (fun t h => (ht t h).1.continuousAt.continuousWithinAt)
    (fun t h => (ht t (Ioo_subset_Icc_self h)).1.differentiableWithinAt)
  have hi := (ht x (Ioo_subset_Icc_self hx)).2
  have hd' := sub_pos.mpr had
  rw [heq,abs_mul,abs_div,abs_of_pos (ha.trans hx.1),abs_of_pos hd',← mul_div_assoc,
    div_le_iff₀ hd'] at hi
  have hq : p * (pos (p-1) - pos (p+2)) ≤ 12*x := by
    have hw := congrArg (fun y => y*pos p) (PressureWindow.sq h₀)
    linarith only [hw,mul_le_mul_of_nonneg_left hd h₀.le,hac,hx.1]
  apply lt_of_mul_lt_mul_left _ (ha.trans hx.1).le
  linarith only [mul_le_mul_of_nonneg_left hi h₀.le,mul_le_mul_of_nonneg_left hq he.le,
    mul_pos (ha.trans hx.1) he]

theorem of_counts (h : Endpoints R C)
    (hc : Tendsto (fun p => p * |C p (pos (p-1)) - C p (pos (p+2))|) atTop (𝓝 0)) :
    Shape (F R) (j R) := by
  apply PressureTuple.shape
  have hz : Tendsto pos atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have hu := (hc.const_mul 4).add (hz.const_mul (184*R.K))
  simp only [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun p => mul_nonneg (sqrt_nonneg _)
      (sub_nonneg.mpr (PressureTuple.mono R (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [h,eventually_ge_atTop (4:ℝ)] with p ht hp
  obtain ⟨s,r,hs,hr,hn,hn'⟩ := ht
  simpa only [hn,hn',mul_assoc] using (jump hp hs hr).2

theorem of_derivative (h : Endpoints R C) (hc : ScaleSmall C) :
    Shape (F R) (j R) :=
  of_counts h (small_counts hc)

end OracleCount.Penalised.Extreme.Fast.PressureScale
