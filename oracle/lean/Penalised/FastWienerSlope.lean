module
public import Penalised.FastWienerTheorem
import Mathlib.Tactic

/-! Condition (3) in oracle/notes/response-profile.md, The exact obstruction. Every choice of supporting slopes has the same unit increment limit, including the left derivative at a corner. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerSlope
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid FlankMesh FlankExample LongResponse
open scoped Classical

def leftSlope (p : ℝ) := derivWithin (F pool) (Iio (pos p)) (pos p)

theorem concave : ConcaveOn ℝ univ (F pool) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hu := add_le_add (mul_le_mul_of_nonneg_left (PressureTuple.tangent pool z x) ha)
    (mul_le_mul_of_nonneg_left (PressureTuple.tangent pool z y) hb)
  change _ ≤ F pool z
  linear_combination hu + (F pool z - z*PressureTuple.slope (opt pool z) z)*hab

theorem derivative (t : ℝ) :
    HasDerivWithinAt (F pool) (derivWithin (F pool) (Iio t) t) (Iio t) t := by
  have h := concave.neg.differentiableWithinAt_Iio_of_mem_interior (x := t) (by simp)
  exact (show DifferentiableWithinAt ℝ (F pool) (Iio t) t by simpa using h.neg).hasDerivWithinAt

theorem supports (p : ℝ) : NearSupport (F pool) (pos p) (leftSlope p) 0 := by
  intro u _
  have hi : pos p ∈ interior (univ : Set ℝ) := by simp
  unfold leftSlope
  rcases lt_trichotomy u (pos p) with hl|he|hr
  · have h := concave.leftDeriv_le_slope (mem_univ u) (mem_univ _) hl
      (derivative _).differentiableWithinAt
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hl)] at h
    linarith only [h]
  · simp [he]
  have h := (concave.neg.leftDeriv_le_rightDeriv_of_mem_interior hi).trans
    (concave.neg.rightDeriv_le_slope_of_mem_interior hi (mem_univ u) hr)
  rw [derivWithin.neg,slope_def_field,le_div_iff₀ (sub_pos.mpr hr)] at h
  simp only [Pi.neg_apply] at h
  linarith only [h]

theorem any_support {g : ℝ → ℝ} (hg : ∀ p ≥ 1, NearSupport (F pool) (pos p) (g p) 0) :
    Tendsto (fun p => √p*(g (p+1)-g p)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hm⟩ := PressureSlope.unit_bound WienerTheorem.shape
    (by positivity : 0 < ε/5)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (4:ℝ)] with p hp hq
  obtain ⟨ha,hab,hbc,hcd,_⟩ := PressureWindow.window hq
  obtain ⟨h₁,h₂⟩ := bridge_sandwich ha hab hbc hcd
    (PressureTuple.support pool (by linarith)) (hg _ (by linarith)) (hg _ (by linarith))
    (PressureTuple.support pool (by linarith))
  rw [zero_div,zero_div,add_zero,add_zero] at h₂
  have hu := hm p hp (p+2) (by linarith) (p-1) (by linarith)
  rw [PressureSlope.span,show p+2-(p-1) = 3 by ring,abs_of_pos (by norm_num : (0:ℝ)<3)] at hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) h₁)]
  exact (mul_le_mul_of_nonneg_left (h₂.trans (le_abs_self _)) (sqrt_nonneg p)).trans_lt
    (by linarith only [hu,he])

/-- A statement using the one-sided derivative convention of the notes. -/
theorem left_increment :
    Tendsto (fun p => √p * (leftSlope (p+1)-leftSlope p)) atTop (𝓝 0) :=
  any_support (fun p _ => supports p)

end OracleCount.Penalised.Extreme.Fast.WienerSlope
