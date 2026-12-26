module
public import Penalised.BoundaryCost
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! A quadratic penalty in the distance between two fits absorbs a small tilt. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B D : Bins} {w p q A δ : ℝ} {f : ℝ → ℝ}

private theorem tilt_pointwise (hq : |q| ≤ 1/4) (u v z : ℝ) :
    q*((u-z)^2-(v-z)^2) ≤ (1/2:ℝ)*(u-v)^2 + 4*q^2*(v-z)^2 := by
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hq).2 (sq_nonneg (u-v)),
    sq_nonneg ((u-v)/2 - 2*q*(v-z))]

private theorem fit_int (hf : ContinuousOn f (Icc 0 1)) (h : FreePartition B) (X : Fin n → ℝ) :
    IntervalIntegrable (fun t => (histogram X B t - f t)^2) volume 0 1 := by
  have hm : MemLp (histogram X B) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (h.histogram_integrable X).1.aestronglyMeasurable).mpr
      (h.integrate X (fun c _ => c^2) (fun _ => continuous_const)).1.1
  have hn : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    have hc : ContinuousOn f (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact hf
    exact (memLp_two_iff_integrable_sq hc.intervalIntegrable.1.aestronglyMeasurable).mpr
      (hc.pow 2).intervalIntegrable.1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hm.sub hn).integrable_sq

theorem nearMax_tilt (hf : ContinuousOn f (Icc 0 1)) (hq : |q| ≤ 1/4)
    (h : NearMax w δ (fun C => lsScore X p C - q*n*histLoss f X C) B)
    (hd : Valid w D)
    (ha : lsScore X p B - lsScore X p D + (n:ℝ)/2 *
      (∫ t in (0:ℝ)..1, (histogram X D t - histogram X B t)^2) ≤ A) :
    NearMax w (δ + A + 4*q^2*n*histLoss f X B)
      (fun C => lsScore X p C - q*n*histLoss f X C) D := by
  have hb := fit_int hf h.valid.1 X
  have hi := fit_int hf hd.1 X
  have hj := boundary_dist_int hd.1 h.valid.1 X
  have bound := intervalIntegral.integral_mono_on zero_le_one
    ((hi.sub hb).const_mul q) ((hj.const_mul (1/2:ℝ)).add (hb.const_mul (4*q^2)))
    (fun t _ => tilt_pointwise hq (histogram X D t) (histogram X B t) (f t))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hb,
    intervalIntegral.integral_add (hj.const_mul _) (hb.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at bound
  refine ⟨hd,fun C hc => ?_⟩
  have hk := h.bound C hc
  simp only [histLoss] at hk ⊢
  linarith only [hk,ha,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)]

end OracleCount.Penalised
