module

public import TailCounts.Family
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Mixtures of exponentials

mix L j y = Σ_k 2^{-k-1} L_k^{-j} e^{-y/L_k} with L_k ≥ 1. The case j = 0 is the tail Ψ, the case
j = 1 is g, and differentiation raises j by one with a change of sign. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount

variable {L : ℕ → ℝ} {y : ℝ}

def mixTerm (L : ℕ → ℝ) (j k : ℕ) (y : ℝ) : ℝ :=
  (1 / 2) ^ (k + 1) * (1 / L k) ^ j * Real.exp (-y / L k)

def mix (L : ℕ → ℝ) (j : ℕ) (y : ℝ) : ℝ := ∑' k, mixTerm L j k y

theorem half_summable : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) :=
  (summable_nat_add_iff 1).mpr summable_geometric_two

theorem half_tsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]; norm_num

theorem mixTerm_pos (hL : ∀ k, 1 ≤ L k) (j k : ℕ) (y : ℝ) : 0 < mixTerm L j k y := by
  have : 0 < L k := one_pos.trans_le (hL k)
  unfold mixTerm; positivity

theorem mixTerm_le (hL : ∀ k, 1 ≤ L k) (j k : ℕ) (hy : 0 ≤ y) :
    mixTerm L j k y ≤ (1 / 2) ^ (k + 1) := by
  have h0 : 0 < L k := one_pos.trans_le (hL k)
  have h1 : (1 / L k) ^ j ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one h0).mpr (hL k))
  have h2 : Real.exp (-y / L k) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  unfold mixTerm
  calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 * 1 := by gcongr
    _ = _ := by ring

theorem mix_summable (hL : ∀ k, 1 ≤ L k) (j : ℕ) (hy : 0 ≤ y) :
    Summable fun k => mixTerm L j k y :=
  half_summable.of_nonneg_of_le (fun k => (mixTerm_pos hL j k y).le) fun k => mixTerm_le hL j k hy

theorem mixTerm_le_mix (hL : ∀ k, 1 ≤ L k) (j k : ℕ) (hy : 0 ≤ y) :
    mixTerm L j k y ≤ mix L j y :=
  (mix_summable hL j hy).le_tsum k fun i _ => (mixTerm_pos hL j i y).le

theorem mix_pos (hL : ∀ k, 1 ≤ L k) (j : ℕ) (hy : 0 ≤ y) : 0 < mix L j y :=
  (mixTerm_pos hL j 0 y).trans_le (mixTerm_le_mix hL j 0 hy)

theorem mix_deriv (hL : ∀ k, 1 ≤ L k) (j : ℕ) (hy : 0 < y) :
    HasDerivAt (mix L j) (-mix L (j + 1) y) y := by
  have h (k : ℕ) (z : ℝ) : HasDerivAt (mixTerm L j k) (-mixTerm L (j + 1) k z) z := by
    have h1 : HasDerivAt (fun z => -z / L k) (-1 / L k) z := (hasDerivAt_id z).neg.div_const _
    refine (h1.exp.const_mul ((1 / 2) ^ (k + 1) * (1 / L k) ^ j)).congr_deriv ?_
    unfold mixTerm; ring
  have := hasDerivAt_tsum_of_isPreconnected (g := mixTerm L j)
    (g' := fun k z => -mixTerm L (j + 1) k z) half_summable isOpen_Ioi isPreconnected_Ioi
    (fun k z _ => h k z) (fun k z hz => by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mixTerm_pos hL _ k z)]
      exact mixTerm_le hL _ k (le_of_lt hz)) (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    (mix_summable hL j zero_le_one) (show y ∈ Ioi 0 from hy)
  rwa [tsum_neg] at this

theorem mix_succ_le (hL : ∀ k, 1 ≤ L k) (j : ℕ) (hy : 0 ≤ y) : mix L (j + 1) y ≤ mix L j y := by
  refine (mix_summable hL _ hy).tsum_le_tsum (fun k => ?_) (mix_summable hL _ hy)
  have h0 : 0 < L k := one_pos.trans_le (hL k)
  have h1 := mixTerm_pos hL j k y
  have : mixTerm L (j + 1) k y = mixTerm L j k y * (1 / L k) := by unfold mixTerm; ring
  rw [this]
  exact mul_le_of_le_one_right h1.le ((div_le_one h0).mpr (hL k))

theorem mix_smooth (hL : ∀ k, 1 ≤ L k) (m : ℕ) : ∀ j, ContDiffOn ℝ m (mix L j) (Ioi 0) := by
  induction m with
  | zero => exact fun j => contDiffOn_zero.mpr fun y hy =>
      (mix_deriv hL j hy).continuousAt.continuousWithinAt
  | succ m ih =>
    intro j
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (mix_deriv hL j hy).differentiableAt.differentiableWithinAt,
      by simp, (ih (j + 1)).neg.congr fun y hy => (mix_deriv hL j hy).deriv⟩

theorem mix_lim (hL : ∀ k, 1 ≤ L k) (j : ℕ) : Tendsto (mix L j) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun y k => mixTerm L j k y)
    (g := fun _ => (0 : ℝ)) half_summable (fun k => ?_) (by
      filter_upwards [eventually_ge_atTop 0] with y hy k
      rw [Real.norm_eq_abs, abs_of_pos (mixTerm_pos hL _ k y)]
      exact mixTerm_le hL j k hy)
  · rw [tsum_zero] at this; exact this
  · have h0 : 0 < L k := one_pos.trans_le (hL k)
    have h1 : Tendsto (fun y : ℝ => -y / L k) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const h0
    have := (Real.tendsto_exp_atBot.comp h1).const_mul ((1 / 2) ^ (k + 1) * (1 / L k) ^ j)
    simpa [mixTerm] using this

/-- y g(y) ≤ 1, from t e^{-t} ≤ 1. -/
theorem mul_mix_le (hL : ∀ k, 1 ≤ L k) (hy : 0 ≤ y) : y * mix L 1 y ≤ 1 := by
  unfold mix
  rw [← tsum_mul_left, ← half_tsum]
  refine ((mix_summable hL 1 hy).mul_left y).tsum_le_tsum (fun k => ?_) half_summable
  have h0 : 0 < L k := one_pos.trans_le (hL k)
  have h1 : y / L k * Real.exp (-y / L k) ≤ 1 := by
    have h2 := Real.add_one_le_exp (y / L k)
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  calc y * mixTerm L 1 k y = (1 / 2) ^ (k + 1) * (y / L k * Real.exp (-y / L k)) := by
        unfold mixTerm; ring
    _ ≤ (1 / 2) ^ (k + 1) * 1 := by gcongr
    _ = _ := mul_one _

theorem mixGen (hL : ∀ k, 1 ≤ L k) : TailGen (mix L 1) (mix L 0) := by
  have hp {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  refine ⟨fun y hy => mix_pos hL 1 (hp hy).le,
    fun y hy => (mix_deriv hL 1 (hp hy)).continuousAt.continuousWithinAt, ?_,
    fun y hy => mix_deriv hL 0 (hp hy), mix_lim hL 0⟩
  intro a ha b hb hab
  refine (mix_summable hL _ (hp hb).le).tsum_le_tsum (fun k => ?_) (mix_summable hL _ (hp ha).le)
  have h0 : 0 < L k := one_pos.trans_le (hL k)
  unfold mixTerm
  gcongr

end OracleCount
