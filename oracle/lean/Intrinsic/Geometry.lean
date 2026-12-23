module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Geometry of minimum residual histograms. P is the trend space, Q the
space of functions constant on the mandatory subdivisions. -/

open scoped RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- How well the mandatory means resolve each trend. -/
def Resolves (a : ℝ) : Prop :=
  ∀ y ∈ P, ‖Qᗮ.starProjection y‖ ≤ a * ‖y‖

/-- Transfer the approximation bound on the trend space to all errors by duality. -/
theorem projected_error {a : ℝ} (ha : 0 ≤ a) (h : Resolves P Q a) (x : E) :
    ‖P.starProjection x‖ ≤ ‖Q.starProjection x‖ + a * ‖x‖ := by
  let y := P.starProjection x
  have hy : y ∈ P := P.starProjection_apply_mem x
  have hxy : ⟪x, y⟫ = ‖y‖ ^ 2 := by
    have hz := P.starProjection_inner_eq_zero x y hy
    rw [inner_sub_left] at hz
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp hz
  have key : ‖y‖ ^ 2 ≤ (‖Q.starProjection x‖ + a * ‖x‖) * ‖y‖ := by
    have split : ⟪x, y⟫ = ⟪Q.starProjection x, y⟫ + ⟪x, Qᗮ.starProjection y⟫ := by
      rw [Q.inner_starProjection_left_eq_right, ← inner_add_right,
          Q.starProjection_add_starProjection_orthogonal]
    rw [← hxy, split]
    have aux := mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg x)
    nlinarith only [aux, real_inner_le_norm (Q.starProjection x) y,
      real_inner_le_norm x (Qᗮ.starProjection y)]
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hz | hp
  · rw [← hz]
    exact add_nonneg (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))
  · rw [sq] at key
    exact le_of_mul_le_mul_right key hp

/-- H minimizes the residual against its own trend, C is the true-loss
comparator. Only the comparison of their residual scores is needed. -/
theorem residual_bound {a : ℝ} (ha : 0 ≤ a) (h : Resolves P Q a)
    {f H C : E} (hmin : ‖Pᗮ.starProjection H‖ ^ 2 ≤ ‖Pᗮ.starProjection C‖ ^ 2) :
    (1 - a) * ‖H - f‖ ≤
      ‖C - f‖ + 2 * ‖Pᗮ.starProjection f‖ + ‖Q.starProjection (H - f)‖ := by
  have hcmp : ‖Pᗮ.starProjection H‖ ≤ ‖Pᗮ.starProjection C‖ := by
    nlinarith [norm_nonneg (Pᗮ.starProjection C)]
  have hc := Pᗮ.norm_starProjection_apply_le (C - f)
  rw [map_sub] at hc
  have hh : ‖Pᗮ.starProjection (H - f)‖ ≤ ‖C - f‖ + 2 * ‖Pᗮ.starProjection f‖ := by
    rw [map_sub]
    have ht := norm_sub_le_norm_sub_add_norm_sub (Pᗮ.starProjection C) (Pᗮ.starProjection f) 0
    simp only [sub_zero] at ht
    linarith [norm_sub_le (Pᗮ.starProjection H) (Pᗮ.starProjection f)]
  have ht := norm_add_le (P.starProjection (H - f)) (Pᗮ.starProjection (H - f))
  rw [P.starProjection_add_starProjection_orthogonal] at ht
  linarith [projected_error P Q ha h (H - f)]

/-- A bound ready for the expected-risk transfer lemma. -/
theorem root_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (h : Resolves P Q a)
    {f H C : E} (hmin : ‖Pᗮ.starProjection H‖ ^ 2 ≤ ‖Pᗮ.starProjection C‖ ^ 2) :
    ‖H - f‖ ≤ ‖C - f‖ + 2 * (a * ‖C - f‖ +
      2 * ‖Pᗮ.starProjection f‖ + ‖Q.starProjection (H - f)‖) := by
  have hb := residual_bound (f := f) P Q ha h hmin
  by_cases hl : ‖H - f‖ ≤ ‖C - f‖
  · linarith [mul_nonneg ha (norm_nonneg (C - f)), norm_nonneg (Pᗮ.starProjection f),
      norm_nonneg (Q.starProjection (H - f))]
  · linarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (not_le.mp hl).le)]

end OracleCount.Intrinsic
