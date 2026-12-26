module
public import Penalised.BoundaryFamily
public import Penalised.Drift
import Mathlib.Tactic

/-! Uniform height control for every admissible bin in a boundary window. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {w z U : ℝ}

def boundaryEnergy (f : ℝ → ℝ) (w z : ℝ) : ℝ :=
  ∫ t in (max 0 (z-3*w))..(min 1 (z+3*w)), (deriv f t)^2

def BoundaryNoise (X : Fin n → ℝ) (f : ℝ → ℝ) (w z U : ℝ) : Prop :=
  ∀ l r, 0 ≤ l → r ≤ 1 → z-3*w ≤ l → r ≤ z+3*w → w ≤ r-l →
    |sampleMass X l r - ∫ t in l..r, f t| ≤ U

theorem boundaryEnergy_nonneg (f : ℝ → ℝ) (hw : 0 < w) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ boundaryEnergy f w z :=
  intervalIntegral.integral_nonneg_of_forall
    ((max_le hz.1 (by linarith)).trans (le_min hz.2 (by linarith))) (fun _ => sq_nonneg _)

private theorem window_diff (hf : H1Density f) {a b s t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (f t-f s)^2 ≤ (b-a)*(∫ y in a..b, deriv f y ^ 2) := by
  have hab := (hs.trans hst).trans ht
  have hi := hf.sq.mono_set (show uIcc a b ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le hab,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb)
  have he := H1_slope_error hf 0 (ha.trans hs) hst ht hb
  simp only [zero_mul,sub_zero] at he
  refine he.trans ?_
  exact mul_le_mul (by linarith) (intervalIntegral.integral_mono_interval hs (hst.trans ht)
    le_rfl (ae_of_all _ (fun _ => sq_nonneg _)) hi)
    (intervalIntegral.integral_nonneg_of_forall (hst.trans ht) (fun _ => sq_nonneg _))
    (sub_nonneg.mpr hab)

theorem boundary_oscillation (hf : H1Density f) (hw : 0 < w) (hz : z ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (max 0 (z-3*w)) (min 1 (z+3*w))) :
    |f t - f z| ≤ √(6*w*boundaryEnergy f w z) := by
  have hl : max 0 (z-3*w) ≤ z := max_le hz.1 (by linarith)
  have hr : z ≤ min 1 (z+3*w) := le_min hz.2 (by linarith)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hlen : min 1 (z+3*w) - max 0 (z-3*w) ≤ 6*w :=
    by linarith [min_le_right (1:ℝ) (z+3*w), le_max_right (0:ℝ) (z-3*w)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlen (boundaryEnergy_nonneg f hw hz))
  rcases le_total z t with h | h
  · exact window_diff hf (le_max_left _ _) (min_le_left _ _) hl h ht.2
  · rw [sub_sq_comm]
    exact window_diff hf (le_max_left _ _) (min_le_left _ _) ht.1 h hr

theorem boundary_heights (hf : H1Density f) (hw : 0 < w) (hz : z ∈ Icc (0:ℝ) 1)
    (hU : BoundaryNoise X f w z U) :
    LocalHeights X w z (f z) (√(6*w*boundaryEnergy f w z)+U/w) := by
  intro l r hl hr hl' hr' hlen
  have hn := hU l r hl hr hl' hr' hlen
  have hd := hw.trans_le hlen
  have hlr := sub_pos.mp hd
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := l) (b := r) (f := fun y => f y - f z) (C := √(6*w*boundaryEnergy f w z)) (by
      intro y hy
      rw [uIoc_of_le hlr.le] at hy
      rw [Real.norm_eq_abs]
      exact boundary_oscillation hf hw hz
        ⟨(max_le hl hl').trans hy.1.le,hy.2.trans (le_min hr hr')⟩)
  have hfi := (hf.ac.continuousOn.mono (show uIcc l r ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le hlr.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr)).intervalIntegrable
    (μ := volume)
  rw [intervalIntegral.integral_sub hfi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs,abs_of_pos hd] at hi
  rw [sampleHeight,div_sub' hd.ne',abs_div,abs_of_pos hd,add_comm]
  refine le_trans (div_le_div_of_nonneg_right ((abs_sub_le _ (∫ t in l..r, f t) _).trans
    (add_le_add hn hi)) hd.le) ?_
  rw [add_div,mul_div_cancel_right₀ _ hd.ne']
  exact add_le_add_left (div_le_div_of_nonneg_left ((abs_nonneg _).trans hn) hw hlen) _

theorem boundary_height_sq (f : ℝ → ℝ) (n : ℕ) (hw : 0 < w) (hz : z ∈ Icc (0:ℝ) 1)
    (U : ℝ) : n*w*(√(6*w*boundaryEnergy f w z)+U/w)^2 ≤
      12*n*w^2*boundaryEnergy f w z + 2*n/w*U^2 := by
  have hs (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a-b)]
  refine (mul_le_mul_of_nonneg_left (hs _ _) (by positivity : 0 ≤ (n:ℝ)*w)).trans_eq ?_
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (boundaryEnergy_nonneg f hw hz))]
  field_simp
  ring

end OracleCount.Penalised
