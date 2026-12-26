module
public import RegularSecond.Continuous.Wave

/-! # Rescaling a real histogram grid to the unit grid

An affine change of variables sends a grid of width h and origin a to
unit cells. It preserves the domain for arbitrary origins on the line
and for origin zero on the half-line. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

theorem affine_integral (hh : 0 < h) (a : ℝ) (g : ℝ → ℝ) :
    ∫ t, g (h * t + a) = h⁻¹ * ∫ t, g t := by
  rw [Measure.integral_comp_mul_left (fun t => g (t+a)), integral_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

theorem affine_memLp (hh : 0 < h) (a : ℝ) (hf : MemLp f 2 volume) :
    MemLp (fun t => f (h * t + a)) 2 volume := by
  have hf' := shift_memLp hf a
  have hm : AEStronglyMeasurable (fun t => f (h * t + a)) volume :=
    hf'.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hh.ne')
  exact (memLp_two_iff_integrable_sq hm).mpr (hf'.integrable_sq.comp_mul_left' hh.ne')

theorem affine_h1 (H : H1 U f v) (hU : IsDom U) (hh : 0 < h) (ha : Aligned U a) :
    H1 U (fun t => f (h * t + a)) (fun t => h * v (h * t + a)) := by
  have hm (t : ℝ) : h * t + a ∈ U ↔ t ∈ U := by
    rcases hU with rfl | rfl
    · simp
    rcases ha with rfl | hu
    · rw [add_zero, mem_Ioi, mem_Ioi, mul_pos_iff_of_pos_left hh]
    · rw [hu]; simp
  refine ⟨affine_memLp hh a H.sq, (affine_memLp hh a H.slope).const_mul _,
    fun t ht => H.off _ (mt (hm t).mp ht), fun t ht => ?_, fun x hx y hy => ?_⟩
  · rw [H.offs _ (mt (hm t).mp ht), mul_zero]
  · rw [H.ftc _ ((hm x).mpr hx) _ ((hm y).mpr hy), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add v hh.ne' a, smul_eq_mul, mul_inv_cancel_left₀ hh.ne']

theorem affine_dev (hh : 0 < h) (a : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    dev (fun x => e (h * x + a)) 1 t = Shift.dev a e h (h * t + a) := by
  have hb : bin h a (h * t + a) = bin 1 0 t := by
    unfold bin
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hh.ne', sub_zero, div_one]
  have hm (j : ℤ) : mass (fun x => e (h * x + a)) 1 0 j = mass e h a j / h := by
    unfold mass cell
    rw [← intervalIntegral.integral_of_le (by nlinarith), ← intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_comp_mul_add e hh.ne' a, smul_eq_mul, div_eq_inv_mul]
    congr 2 <;> ring
  simp only [dev, Shift.dev, avg, hb, hm, div_one]

theorem aligned_shift (M : LineSpline.Mod U v C T) (ha : Aligned U a) :
    LineSpline.Mod U (fun x => v (x+a)) C T := by
  rcases ha with rfl | rfl
  · simpa using M
  refine ⟨M.meas.comp (measurable_id.add_const a), shift_memLp M.sq a,
    fun _ hx => absurd trivial hx, M.pos, fun t ht => ?_⟩
  have h2 := M.shift t ht
  rw [setIntegral_univ] at h2 ⊢
  rw [← integral_add_right_eq_self (fun x => (v (x + t) - v x) ^ 2) a] at h2
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) h2
  simp only [add_right_comm]

theorem shift_dev_norm (M : LineSpline.Mod U v C T) (hU : IsDom U)
    (ha : Aligned U a) (hh : 0 < h) (hT : h ≤ T) :
    √(∫ x, Shift.dev a v h x ^ 2) ≤ √(2 * C * h) := by
  have he (x : ℝ) : Shift.dev a v h (x+a) = dev (fun x => v (x+a)) h x := by
    have hb : bin h a (x+a) = bin h 0 x := by unfold bin; simp
    have hm (j : ℤ) : mass v h a j = mass (fun x => v (x+a)) h 0 j := by
      unfold mass cell
      rw [← intervalIntegral.integral_of_le (by nlinarith), ← intervalIntegral.integral_of_le (by nlinarith),
        intervalIntegral.integral_comp_add_right (f := v) a]
      congr 1 <;> ring
    simp only [Shift.dev, dev, avg, hb, hm]
  rw [← integral_add_right_eq_self (fun x => Shift.dev a v h x ^ 2) a]
  simp_rw [he]
  exact sqrt_le_sqrt ((aligned_shift M ha).var hU hh hT)

end OracleCount.RegularSecond.Continuous
