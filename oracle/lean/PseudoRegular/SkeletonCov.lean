module

public import PseudoRegular.BrownianSegments
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Geometric covariance bound on Brownian increments across scales -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


variable {n : ℕ}

/-- Standard-deviation unit at dyadic level 2(n+i). -/
def skeletonScale (n i : ℕ) : ℝ := (1/2:ℝ)^(n+i)

theorem skeletonScale_pos (n i : ℕ) : 0 < skeletonScale n i := by
  unfold skeletonScale
  positivity

/-- An oriented increment in units of the standard deviation. -/
def skIncr (W : ℝ≥0 → Ω → ℝ) (n i : ℕ) (a b : ℝ) (ω : Ω) :=
  (skeletonScale n i)⁻¹ * (W a.toNNReal ω - W b.toNNReal ω)

private theorem minDiff {s t u v : ℝ} :
    min s u - min s v - min t u + min t v ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (by linarith)]
    grind
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem incr_cov_le (h : IsPreBrownianReal W P) (a b c d : ℝ) :
    cov[fun ω => W a.toNNReal ω - W b.toNNReal ω,
      fun ω => W c.toNNReal ω - W d.toNNReal ω; P] ≤ |a-b| := by
  have := h.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub]
  · simp only [h.covariance_fun_eval,NNReal.coe_min,Real.coe_toNNReal']
    refine minDiff.trans ?_
    grind
  all_goals exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

theorem skeleton_cov_le (h : IsPreBrownianReal W P) {i j : ℕ} (hij : j ≤ i)
    {a b c d C : ℝ} (ha : |a-b| ≤ C * skeletonScale n i ^ 2) :
    cov[skIncr W n i a b,skIncr W n j c d; P] ≤ C * (1/2:ℝ)^(i-j) := by
  unfold skIncr
  rw [covariance_const_mul_left,covariance_const_mul_right]
  have hi := skeletonScale_pos n i
  have hj := skeletonScale_pos n j
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((incr_cov_le h a b c d).trans ha) (inv_nonneg.mpr hj.le)) (inv_nonneg.mpr hi.le)).trans_eq ?_
  have he : skeletonScale n i = skeletonScale n j * (1/2:ℝ)^(i-j) := by
    rw [skeletonScale,skeletonScale, ← pow_add,show n+j+(i-j) = n+i by omega]
  field_simp
  rw [he]
  ring

private theorem row_part {C : ℝ} (hc : 0 ≤ C) (S : Finset (Fin n))
    (g : Fin n → ℕ) (hg : Set.InjOn g S) (hl : ∀ j ∈ S, g j < n)
    (f : Fin n → ℝ) (hf : ∀ j ∈ S, f j ≤ C * (1/2:ℝ)^(g j)) :
    (∑ j ∈ S, f j) ≤ C * 2 := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image hg]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_geometric_two_le n)) hc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hl k hk)
  · intros; positivity

theorem skIncr_isGaussian (h : IsPreBrownianReal W P) (n : ℕ) (a b : Fin n → ℝ) :
    IsGaussianProcess (fun i : Fin n => skIncr W n i.val (a i) (b i)) P := by
  apply h.isGaussianProcess.of_isGaussianProcess
  intro i
  refine ⟨{(a i).toNNReal,(b i).toNNReal},
    { toFun := fun x => (skeletonScale n i.val)⁻¹ *
        (x ⟨(a i).toNNReal,by simp⟩ - x ⟨(b i).toNNReal,by simp⟩)
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring },fun _ => rfl⟩

theorem skIncr_variance (h : IsPreBrownianReal W P) {a b : Fin n → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (ha : ∀ i, |a i - b i| ≤ C * skeletonScale n i.val ^ 2) :
    Var[fun ω => ∑ i : Fin n, skIncr W n i.val (a i) (b i) ω; P] ≤ n * (4*C) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let X := fun i : Fin n => skIncr W n i.val (a i) (b i)
  have hm (i : Fin n) : MemLp (X i) 2 P := ((skIncr_isGaussian h n a b).hasGaussianLaw_eval i).memLp_two
  rw [variance_fun_sum hm]
  have hs : (∑ _i : Fin n, (C*2 + C*2)) = n * (4*C) := by simp; ring
  refine (Finset.sum_le_sum ?_).trans_eq hs
  intro i _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val ≤ i.val)]
  apply add_le_add
  · refine row_part hc _ (fun j => i.val-j.val) ?_ ?_ _ ?_
    · intro j hj k hk he
      simp only [Finset.mem_coe,Finset.mem_filter] at hj hk
      dsimp only at he
      omega
    · intros; omega
    · intro j hj
      exact skeleton_cov_le h (Finset.mem_filter.mp hj).2 (ha i)
  · refine row_part hc _ (fun j => j.val-i.val) ?_ ?_ _ ?_
    · intro j hj k hk he
      simp only [Finset.mem_coe,Finset.mem_filter] at hj hk
      dsimp only at he
      omega
    · intros; omega
    · intro j hj
      rw [covariance_comm]
      exact skeleton_cov_le h (le_of_not_ge (Finset.mem_filter.mp hj).2) (ha j)

end OracleCount.PseudoRegular
