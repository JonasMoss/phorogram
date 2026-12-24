module

public import GridGeneral.BestStrict
import Mathlib.Tactic

/-! Optional midpoint refinement for the positive information rate construction.
The sample identity is deterministic. The second calculation is in the limiting
Gaussian contrast experiment, and does not assume independence across blocks. -/

open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.Information

private theorem min_gain (u v : ℝ) : min u v = u - max 0 (u-v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  ring

/-- Optional midpoint split. The reduction in loss is the positive part of
the squared true mass contrast minus the squared error contrast, per unit width. -/
theorem optional_midpoint {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ} (X : Fin n → ℝ)
    {l r : ℝ} (hlr : l < r) :
    let t := (l+r)/2
    min (binLossOf f X l r) (binLossOf f X l t + binLossOf f X t r) =
      binLossOf f X l r - max 0
        (((prim f t - prim f l - (prim f r - prim f t))^2 -
          (massErr f X l t - massErr f X t r)^2)/(r-l)) := by
  intro t
  have hl : l < t := by unfold t; linarith
  have hr : t < r := by unfold t; linarith
  rw [min_gain]
  congr 2
  have hj : massErr f X l r = massErr f X l t + massErr f X t r := by
    unfold massErr
    rw [← sampleMass_split X hl.le hr.le]
    ring
  have hcont : Continuous (fun x => (f x - 0)^2) := by fun_prop
  have hj' := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable l t) (hcont.intervalIntegrable t r)
  rw [loss_centered hf hlr 0, loss_centered hf hl 0, loss_centered hf hr 0, hj, ← hj',
    show t-l = (r-l)/2 by unfold t; ring, show r-t = (r-l)/2 by unfold t; ring]
  have hw := sub_pos.mpr hlr
  field_simp
  ring

/-- Expected scaled block cost after an optional midpoint cut, with the
shared noise already averaged. Here A is squared slope, b density, t width. -/
def midpointCost (A b t : ℝ) : ℝ :=
  ∫ z, min (b + A*t^3/12) (b + A*t^3/48 + b*z^2) ∂gaussianReal 0 1

theorem midpointCost_eq {A b t : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ht : 0 ≤ t) :
    midpointCost A b t =
      b + A*t^3/12 - b * GridGeneral.gain (A*t^3/(16*b)) 0 := by
  let s := A*t^3/(16*b)
  have hs : 0 ≤ s := by unfold s; positivity
  have hi : Integrable (fun z : ℝ => max 0 (s - (z - 0)^2)) (gaussianReal 0 1) :=
    (integrable_const s).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => GridGeneral.gain_abs hs z 0)
  have he (z : ℝ) : min (b + A*t^3/12) (b + A*t^3/48 + b*z^2) =
      b + A*t^3/12 - b * max 0 (s - (z-0)^2) := by
    rw [min_gain, mul_max_of_nonneg _ _ hb.le, mul_zero]
    congr 2
    unfold s
    field_simp
    ring
  unfold midpointCost GridGeneral.gain
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hi.const_mul b), integral_const_mul]
  simp [s]

theorem midpoint_strict {A b t : ℝ} (hA : 0 < A) (hb : 0 < b) (ht : 0 < t) :
    midpointCost A b t / t < b / t + A*t^2/12 := by
  have hg : 0 < GridGeneral.gain (A*t^3/(16*b)) 0 := GridGeneral.gain_pos (by positivity) _
  rw [midpointCost_eq hA.le hb ht.le, div_lt_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith [mul_pos hb hg]

theorem classical_midpoint {A b t : ℝ} (hA : 0 < A) (hb : 0 < b) (ht : 0 < t)
    (hopt : A*t^3 = 6*b) :
    b + A*t^3/12 - midpointCost A b t =
      b * (∫ z, max 0 (3/8 - z^2) ∂gaussianReal 0 1) ∧
    0 < b + A*t^3/12 - midpointCost A b t := by
  rw [midpointCost_eq hA.le hb ht.le, sub_sub_cancel,
    show A*t^3/(16*b) = 3/8 by rw [hopt]; field_simp; ring]
  constructor
  · simp [GridGeneral.gain]
  exact mul_pos hb (GridGeneral.gain_pos (by norm_num) _)

end OracleCount.Information
