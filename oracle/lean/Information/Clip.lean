module

public import SharpRisk.Squares
import Mathlib.Tactic

/-! A bounded differences score for all finite interval partitions.
The cutoff is per unit length. This cancels the reciprocal bin width in a
single observation change, without a minimum width assumption. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Information
open SharpRisk

variable {n : ℕ} {f : ℝ → ℝ} {m M : ℝ} {B : Bins} {allowed : ℝ → Prop}
  {X Y : Fin n → ℝ}

/-- Integrate the clipped mean squared loss on each bin. -/
def score (f : ℝ → ℝ) (m M : ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, min (m^2 * binLossOf f X e.1 e.2) (M * (e.2-e.1))

theorem score_le_loss (f : ℝ → ℝ) (m M : ℝ) (X : Fin n → ℝ) (B : Bins) :
    score f m M X B ≤ m^2 * lossOf f X B := by
  rw [lossOf, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

theorem score_nonneg (hB : PartitionOn allowed B) (hM : 0 ≤ M) : 0 ≤ score f m M X B := by
  unfold score
  refine Finset.sum_nonneg fun e he => ?_
  have hw := (hB.proper e he).2.1.le
  exact le_min (mul_nonneg (sq_nonneg _) (binLossOf_nonneg hw))
    (mul_nonneg hM (sub_nonneg.mpr hw))

theorem score_le_cap (hB : PartitionOn allowed B) : score f m M X B ≤ M := by
  have h : (∑ e ∈ B, (e.2-e.1)) = (1:ℝ) := by
    simpa [intervalIntegral.integral_const] using
      (hB.integrate X (fun _ _ => (1 : ℝ)) (fun _ => continuous_const)).2.symm
  calc
    _ ≤ ∑ e ∈ B, M * (e.2-e.1) := Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = M := by rw [← Finset.mul_sum, h, mul_one]

private theorem loss_eq (hf : ContinuousOn f (Icc 0 1)) (X : Fin n → ℝ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    binLossOf f X l r = bias (ext f) l r + massErr (ext f) X l r ^ 2 / (r - l) := by
  have hc : Continuous (ext f) := hf.comp_continuous (by fun_prop) clip_mem
  rw [← binLossOf_bias hc X hlr]
  unfold binLossOf
  rw [intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1.le, hx.2.trans hr⟩)]

theorem measurable_score (hf : ContinuousOn f (Icc 0 1)) (hB : PartitionOn allowed B)
    (n : ℕ) (m M : ℝ) : Measurable (fun X : Fin n → ℝ => score f m M X B) := by
  unfold score
  apply Finset.measurable_sum
  intro e he
  obtain ⟨hl, hlr, hr⟩ := hB.proper e he
  simp_rw [loss_eq hf _ hl hlr hr, massErr]
  exact (measurable_const.mul (measurable_const.add
    (((measurable_sampleMass n _ _).sub measurable_const).pow_const (2:ℕ) |>.div_const _))).min
    measurable_const

private theorem clipped_diff {a x y : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    min (a + x^2) M - min (a + y^2) M ≤ 2 * Real.sqrt M * |x-y| := by
  rcases le_total M (a+y^2) with h | h
  · rw [min_eq_right h]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (by positivity)
  rw [min_eq_left h]
  have hs := Real.sq_sqrt hM
  by_cases h' : |x| + |y| ≤ 2 * Real.sqrt M
  · have h1 : |x| - |y| ≤ |x-y| := by
      linarith [abs_add_le (x-y) y, show |x-y+y| = |x| by ring_nf]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ |x|+|y| by positivity)
    have h3 := mul_le_mul_of_nonneg_left h' (abs_nonneg (x-y))
    nlinarith [sq_abs x, sq_abs y, min_le_left (a+x^2) M]
  · have h1 : |x| - |y| ≤ |x-y| := by
      linarith [abs_add_le (x-y) y, show |x-y+y| = |x| by ring_nf]
    have h2 : Real.sqrt M - |y| ≤ |x-y| := by linarith [abs_nonneg (x-y)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg M),
      sq_nonneg (Real.sqrt M - |y|), sq_abs y, min_le_right (a+x^2) M]

private theorem bin_change (hf : ContinuousOn f (Icc 0 1)) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hm : 0 ≤ m) (hM : 0 ≤ M) :
    |min (m^2 * binLossOf f X l r) (M * (r-l)) -
      min (m^2 * binLossOf f Y l r) (M * (r-l))| ≤
       2 * Real.sqrt M * m * |sampleMass X l r - sampleMass Y l r| := by
  have hw := sub_pos.mpr hlr
  let a := m^2 * bias (ext f) l r / (r-l)
  let x (W : Fin n → ℝ) := m * massErr (ext f) W l r / (r-l)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sq_nonneg _) (bias_nonneg hlr.le)) hw.le
  have he (W : Fin n → ℝ) :
      min (m^2 * binLossOf f W l r) (M * (r-l)) = min (a + x W ^ 2) M * (r-l) := by
    rw [min_mul_of_nonneg _ _ hw.le, loss_eq hf W hl hlr hr]
    congr 1
    dsimp [a, x]
    field_simp
  rw [he X, he Y, ← sub_mul, abs_mul, abs_of_pos hw]
  have h : |min (a + x X ^ 2) M - min (a + x Y ^ 2) M| ≤ 2 * Real.sqrt M * |x X - x Y| := by
    apply abs_sub_le_iff.mpr
    exact ⟨clipped_diff ha hM, by rw [abs_sub_comm (x X)]; exact clipped_diff ha hM⟩
  refine (mul_le_mul_of_nonneg_right h hw.le).trans_eq ?_
  unfold x massErr
  rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_right, abs_div, abs_mul, abs_of_nonneg hm,
    abs_of_pos hw]
  field_simp

private def hit (x : ℝ) (e : ℝ × ℝ) := if e.1 ≤ x ∧ x < e.2 then (1 : ℝ) else 0

private theorem sum_hit (hB : PartitionOn allowed B) (x : ℝ) :
    ∑ e ∈ B, hit x e ≤ 1 := by
  by_cases h : ∃ e ∈ B, x ∈ Ico e.1 e.2
  · obtain ⟨e, he, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem e he]
    · exact le_of_eq (ite_eq_left hx)
    intro g hg hge
    exact ite_eq_right fun h' => disjoint_left.mp (hB.disjoint hg he hge) h' hx
  · push Not at h
    rw [Finset.sum_eq_zero (fun e he => show hit x e = 0 from ite_eq_right (h e he))]
    exact zero_le_one

theorem score_change (hf : ContinuousOn f (Icc 0 1)) (hB : PartitionOn allowed B)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (i : Fin n) (hXY : ∀ j, j ≠ i → X j = Y j) :
    |score f m M X B - score f m M Y B| ≤ 4 * Real.sqrt M * m / n := by
  have hmass (e : ℝ × ℝ) :
      |sampleMass X e.1 e.2 - sampleMass Y e.1 e.2| ≤ (hit (X i) e + hit (Y i) e)/n := by
    unfold sampleMass
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      change |hit (X i) e - hit (Y i) e| ≤ _
      unfold hit
      split <;> split <;> norm_num
    · intro j _ hji
      rw [hXY j hji, sub_self]
  unfold score
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let c := 2 * Real.sqrt M * m
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ e ∈ B, c * ((hit (X i) e + hit (Y i) e) / n) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hl, hlr, hr⟩ := hB.proper e he
      exact (bin_change hf hl hlr hr hm hM).trans (mul_le_mul_of_nonneg_left (hmass e) hc)
    _ ≤ c * ((1 + 1) / n) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (sum_hit hB _) (sum_hit hB _)) (Nat.cast_nonneg n)) hc
    _ = _ := by unfold c; ring

end OracleCount.Information
