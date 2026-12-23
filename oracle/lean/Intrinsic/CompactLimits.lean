module

public import Intrinsic.ScaleLimits

open Filter Finset MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic

variable {n : ℕ}
abbrev Depth (n : ℕ) := Fin (level n + 1)
def pin (i : Scale n) : Depth n := ⟨depth i,Nat.lt_succ_of_le (depth_le i)⟩

/-- Coarse-cell labels padded into the common fine alphabet. -/
def label (j : Depth n) (a : Fin (cells n)) : Fin (cells n) :=
  ⟨a.val / 2^(level n + extra n - j.val), (Nat.div_le_self _ _).trans_lt a.isLt⟩

theorem label_width (j : Depth n) :
    2^j.val * 2^(level n + extra n - j.val) = cells n := by
  rw [← pow_add,Nat.add_sub_of_le (by have := j.isLt; omega)]
  rfl

theorem total_depth (n : ℕ) : (∑ j : Depth n, (2:ℝ)^j.val) ≤ 2*K n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℝ)^j)]
  have H := geom_sum_mul (2:ℝ) (level n+1)
  rw [pow_succ] at H
  unfold K
  linarith

variable {f g : ℝ → ℝ} (h : Density f g)
    (s : ∀ n, Sample n → Scale n) (hs : ∀ n, Wins (s n))

include hs in
theorem noise_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (h.law n).expect (fun x =>
      (h.law n).noise (label (pin (s n x))) (dim (s n x)) x)) atTop (𝓝 0) := by
  have H := CellLaw.selected_noise_limit (I := Depth) h.law (fun _ => label)
    (fun _ j => (2:ℝ)^j.val) (fun _ _ => by positivity)
    (fun n x => pin (s n x)) K Kpos total_depth (geometry_limits h s hs).1
  apply oracle_scale
  · intro n
    rw [← (h.law n).expect_const (n := n) 0]
    apply CellLaw.expect_mono
    intro x
    unfold CellLaw.noise dim
    positivity
  refine H.congr fun n => ?_
  rw [CellLaw.expect_mul, div_mul_eq_mul_div]
  rfl

theorem line_nonneg (i : Scale n) (A B : ℕ → ℝ) : 0 ≤ (layout i).lineLoss f A B :=
  sum_nonneg fun j _ => intervalIntegral.integral_nonneg
    ((layout i).increasing (Nat.lt_succ_self j)).le fun _ _ => sq_nonneg _

include hs in
theorem affine_limit :
    ∃ A B : ∀ n, Scale n → ℕ → ℝ,
      (∀ n i, (layout i).sampleLine (A n i) (B n i) = (h.law n).row (layout i).kernel) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (h.law n).expect (fun x =>
        (layout (s n x)).lineLoss f (A n (s n x)) (B n (s n x)))) atTop (𝓝 0) := by
  choose A B hfit hline using fun n (i : Scale n) =>
    (layout i).continuous_bias (h.law n) h.cont (h.masses i) h.deriv h.ftc
  refine ⟨A,B,hfit,?_⟩
  let Y := fun n => (h.law n).expect (fun x =>
    (layout (s n x)).lineLoss f (A n (s n x)) (B n (s n x)))
  have hy (n) : 0 ≤ Y n := by
    unfold Y
    rw [← (h.law n).expect_const (n := n) 0]
    exact CellLaw.expect_mono _ fun x => line_nonneg _ _ _
  refine oracle_scale hy ?_
  let E := ∫ x in (0:ℝ)..1, g x^2
  have he : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have H := ((resolution_limit h s hs).const_mul 12).add ((small_mesh.pow 2).const_mul (12*E))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun n => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Kpos n).le) (hy n)) fun n => ?_
  let R := fun x => (layout (s n x)).risk (h.law n) f + 2*(layout (s n x)).k/n
  have hb : Y n ≤ (h.law n).expect (fun x => 12 * R x + 12*(1/(cells n:ℝ))^2 * E) := by
    apply CellLaw.expect_mono
    intro x
    have hh := hline n (s n x)
    rw [← (layout (s n x)).bias_identity _ h.cont (h.masses _)] at hh
    refine hh.trans (add_le_add_left ?_ _)
    unfold R Layout.risk
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [CellLaw.expect_add, CellLaw.expect_mul, CellLaw.expect_const] at hb
  have hk := Kpos n
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)/K n)).trans ?_
  rw [mul_add, mul_left_comm _ (12:ℝ)]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (cube n) hk.le)
    (by positivity : 0 ≤ 12*(1/(cells n:ℝ))^2 * E)).trans ?_
  have := cells_pos n
  apply le_of_eq
  field_simp

end OracleCount.Intrinsic.Dyadic
