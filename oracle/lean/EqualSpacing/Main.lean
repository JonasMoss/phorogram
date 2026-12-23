module

public import EqualSpacing.Swept
public import EqualSpacing.Range
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Equal gaps are best for the mean maximum

Theorem 1 of `oracle/notes/equal-spacing.md`. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

variable {n : ℕ} {g : ℕ → ℝ} {q : ℝ}

/-- The sums in `equal_spacing` converge if the gaps are bounded. -/
theorem summable_meanMax {G : ℝ} (hG : ∀ i, g i ≤ G) (hq : 0 < q) (hq1 : q < 1) :
    Summable fun m => (1 - q) * q ^ m * meanMax fun j : Fin m => g j :=
  .of_nonneg_of_le (fun m => mul_nonneg (weight_nonneg hq hq1 m) (meanMax_nonneg _))
    (fun m => mul_le_mul_of_nonneg_left (meanMax_le _ fun j => hG j) (weight_nonneg hq hq1 m))
    (summable_weight_mul hq hq1 _)

theorem exists_bound (hn : 0 < n) (h0 : ∀ i, 0 ≤ g i) (hg : Function.Periodic g n) (i : ℕ) :
    g i ≤ ∑ j ∈ range n, g j := by
  rw [← hg.map_mod_nat i]
  exact single_le_sum (fun j _ => h0 j) (mem_range.2 (Nat.mod_lt i hn))

/-- **Equal gaps are best.** Let g 0, g 1, ... ≥ 0 have period n and mean ḡ, and let the number ν
of steps be geometric, P(ν = m) = (1-q) q^m, so P(ν ≥ m) = q^m. Start at one of the n positions i
of the period, and look at Brownian motion at time 0 and at the next ν times, whose gaps are
g i, g (i+1), ..., g (i+ν-1). The expected maximum, averaged over the n positions i, is at most
its value for equal gaps ḡ. All sums over m converge, by `summable_meanMax`. -/
theorem equal_spacing (hn : 0 < n) (h0 : ∀ i, 0 ≤ g i) (hg : Function.Periodic g n)
    (hq : 0 < q) (hq1 : q < 1) :
    (∑ i ∈ range n, ∑' m, (1 - q) * q ^ m * meanMax fun j : Fin m => g (i + j)) / n ≤
      ∑' m, (1 - q) * q ^ m * meanMax fun _ : Fin m => (∑ i ∈ range n, g i) / n := by
  set b := (∑ i ∈ range n, g i) / n with hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw := hasSum_weight hq hq1
  have hw0 := weight_nonneg hq hq1
  have sb : Summable fun m => (1 - q) * q ^ m * meanMax fun _ : Fin m => b :=
    summable_meanMax (g := fun _ => b) (fun _ => le_rfl) hq hq1
  have sg : ∀ i, Summable fun m => (1 - q) * q ^ m * meanMax fun j : Fin m => g (i + j) :=
    fun i => summable_meanMax (g := fun j => g (i + j)) (fun j => exists_bound hn h0 hg _) hq hq1
  set Q : ℕ → ℕ → ℕ → ℝ := fun N i m =>
    ∫ z, min (width (fun j : Fin m => g (i + j)) z) N ∂noise m with hQ
  have bQ : ∀ N i m, ‖(1 - q) * q ^ m * Q N i m‖ ≤
      2 * ((1 - q) * q ^ m * meanMax fun j : Fin m => g (i + j)) := fun N i m => by
    have h := min_bounds (fun j : Fin m => g (i + j)) (Nat.cast_nonneg (α := ℝ) N)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 m) h.1), mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 (hw0 m)
  have sQ : ∀ N i, Summable fun m => (1 - q) * q ^ m * Q N i m := fun N i =>
    .of_norm_bounded ((sg i).mul_left 2) (bQ N i)
  -- the inequality for B = (0,N)
  have h1 : ∀ N : ℕ, ∑ i ∈ range n, ∑' m, (1 - q) * q ^ m * Q N i m ≤
      n * (2 * ∑' m, (1 - q) * q ^ m * meanMax fun _ : Fin m => b) := fun N => by
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have hv : volume (Set.Ioo (0 : ℝ) N) ≠ ⊤ := by finiteness
    have h2 := swept_le hn h0 hg hq hq1 (measurableSet_Ioo (a := (0 : ℝ)) (b := N)) hv
    rw [div_le_iff₀' hn'] at h2
    have h3 : ∀ i, N + ∑' m, (1 - q) * q ^ m * Q N i m ≤
        ∑' m, (1 - q) * q ^ m * meanSwept (Set.Ioo 0 (N : ℝ)) fun j : Fin m => g (i + j) :=
      fun i => by
        have e := (hw.mul_right (N : ℝ)).add (sQ N i).hasSum
        rw [one_mul] at e
        refine hasSum_le (fun m => ?_) e
          (summable_swept hq hq1 measurableSet_Ioo hv fun j => g (i + j)).hasSum
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_meanSwept_interval _ hN) (hw0 m)
    have h4 : ∑' m, (1 - q) * q ^ m * meanSwept (Set.Ioo 0 (N : ℝ)) (fun _ : Fin m => b) ≤
        N + 2 * ∑' m, (1 - q) * q ^ m * meanMax fun _ : Fin m => b := by
      have e := (hw.mul_right (N : ℝ)).add (sb.hasSum.mul_left 2)
      rw [one_mul] at e
      refine hasSum_le (fun m => ?_)
        (summable_swept hq hq1 measurableSet_Ioo hv fun _ => b).hasSum e
      rw [mul_left_comm, ← mul_add]
      exact mul_le_mul_of_nonneg_left (meanSwept_interval_le _ hN) (hw0 m)
    have h5 := (sum_le_sum fun i (_ : i ∈ range n) => h3 i).trans
      (h2.trans (mul_le_mul_of_nonneg_left h4 hn'.le))
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add] at h5
    linarith
  -- N → ∞
  have h6 : Tendsto (fun N => ∑ i ∈ range n, ∑' m, (1 - q) * q ^ m * Q N i m) atTop
      (𝓝 (∑ i ∈ range n, ∑' m, (1 - q) * q ^ m * (2 * meanMax fun j : Fin m => g (i + j)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_tsum_of_dominated_convergence ((sg i).mul_left 2)
      (fun m => (tendsto_min _).const_mul _) (.of_forall fun N m => bQ N i m)
  have h7 := le_of_tendsto h6 (.of_forall h1)
  simp only [mul_left_comm _ (2 : ℝ), tsum_mul_left, ← mul_sum] at h7
  rw [div_le_iff₀' hn']
  exact le_of_mul_le_mul_left h7 two_pos

end OracleCount.EqualSpacing
