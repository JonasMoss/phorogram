module
public import GridCounts.LocalImageTail
public import GridCounts.LocalLimit
public import GridCounts.LocalTailLimit
public import KernelSlope.Risk
import Mathlib.Tactic

/-! # Returning to the slope of the reflected pilot

For oracle/notes/ratio-one-general.md, §4, preceding Lemma 4.
Control the numerical change in the slope on every sample. The
total variation assertion in Lemma 4 concerns the cutoff slopes.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem reflected_cutoff_bound {n : ℕ} {ζ b x : ℝ} {χ : ℝ → ℝ}
    (hz : 0 < ζ) (hb : 0 < b) (h1 : 2*b ≤ 1) (hx : x ∈ Icc ζ (1-ζ))
    (hc : LocalCutoff ζ x χ) (X : Fin n → ℝ) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    |deriv (kernelPilot b X) x - cutSlope χ b x X| ≤
      1000 / b^2 * Real.exp (-(ζ/8)^2/(8*b^2)) := by
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i u => refKernel b u (X i))
    (fun i _ => reflected_images_deriv hb x (X i))).div_const (n:ℝ)
  have he : cutSlope χ b x X = (∑ i, χ (X i) * imageSlope b (x-X i)) / n := by
    simp_rw [imageSlope_score hb]
    rw [cutSlope,← Finset.sum_div,div_div,mul_comm (b^2)]
  unfold kernelPilot
  rw [hsum.deriv,he,← sub_div,← Finset.sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => local_image_tail hz hb h1 hx (hX i) hc))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero,div_zero]
    positivity
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq
    (mul_div_cancel_left₀ _ (by positivity))

theorem reflected_cutoff_error {ζ : ℝ} {b : ℕ → ℝ} (hz : 0 < ζ)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * Real.log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
      ∀ X : Fin n → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) →
        |deriv (kernelPilot (b n) X) x - cutSlope χ (b n) x X| ≤ 1/(n:ℝ)^10 := by
  filter_upwards [local_tail_limit hz hb hlog (local_bandwidth hnb),
    hb.eventually self_mem_nhdsWithin,
    (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hb' h1
  intro x χ hx hc X hX
  exact (reflected_cutoff_bound hz hb' (by linarith) hx hc X hX).trans hn

end OracleCount.GridCone
