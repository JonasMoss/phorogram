module
public import GridCounts.GaussCellSlope
public import GridCounts.PathRecord
import Mathlib.Tactic

/-! # Gaussian comparison on a physical grid cell

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2). The variance
error is relative to the constant-density increment. The squared drift
divided by that same variance is proportional to the rescaled cell length,
so the drift cost sums independently of the number of cells.
-/

open Set MeasureTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Deterministic increment of the path after subtracting the linear target. -/
def cellDrift (f : ℝ → ℝ) (T x s a b : ℝ) :=
  T^2 * ∫ t in a..b, f t - stepLine f x s t

theorem gauss_cell_bound {f : ℝ → ℝ} {L : ℝ≥0} {m D T R x a b : ℝ}
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hd : BoundedSlope 0 1 D f)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h₁ : x-R/T ≤ a) (h₂ : b ≤ x+R/T)
    (s : ℝ) :
    0 < T*(densLaw f).real (Ico a b) ∧
    |(T*(densLaw f).real (Ico a b) - T*(b-a)*f x)/(T*(b-a)*f x)| ≤ D*R/(m*T) ∧
    cellDrift f T x s a b ^ 2 / (T*(b-a)*f x) ≤
      T*(b-a) * (R^2/m * (|s-deriv f x| + L*(R/T))^2) := by
  have hp := sub_pos.mpr hab
  have hD := hd.nonneg
  have hsub := Icc_subset_Icc ha hb
  have hi := (hd.cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hmass : (densLaw f).real (Ico a b) = ∫ t in a..b, f t := by
    rw [path_mass hf ha hab.le hb,prim_sub hf.dens.cont]
    refine intervalIntegral.integral_congr fun t ht' => ext_eq (hsub ?_)
    rwa [uIcc_of_le hab.le] at ht'
  have hbound (t : ℝ) (ht' : t ∈ uIoc a b) :
      ‖f t-f x‖ ≤ D*(R/T) ∧
      ‖f t-stepLine f x s t‖ ≤ (|s-deriv f x|+L*(R/T))*(R/T) := by
    rw [uIoc_of_le hab.le] at ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    apply gauss_cell_pointwise hd hl hx (hsub (Ioc_subset_Icc_self ht'))
    exact abs_le.mpr ⟨by linarith only [ht'.1,h₁],by linarith only [ht'.2,h₂]⟩
  have hden : T*(b-a)*m ≤ T*(b-a)*f x :=
    mul_le_mul_of_nonneg_left (hmin x (Ioo_subset_Icc_self hx)) (by positivity)
  rw [hmass]
  refine ⟨mul_pos ht ?_,?_,?_⟩
  · have h := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (c := m)) hi (fun z hz => hmin z (hsub hz))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    exact (mul_pos hp hm).trans_le h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => (hbound t ht').1
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,abs_of_pos hp] at h
    have hpos := (by positivity : 0 < T*(b-a)*m).trans_le hden
    rw [abs_div,abs_of_pos hpos]
    conv_lhs =>
      lhs
      rw [mul_assoc T (b-a),← mul_sub,abs_mul,abs_of_pos ht]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h ht.le)
      (by positivity) hden).trans_eq ?_
    field_simp
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => (hbound t ht').2
    rw [Real.norm_eq_abs,abs_of_pos hp] at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    rw [cellDrift,mul_pow]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h' (sq_nonneg _))
      (by positivity) hden).trans_eq ?_
    field_simp

end OracleCount.GridCone
