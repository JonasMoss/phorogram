/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/FunctionalLimit/BrokenLine.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

public section

open MeasureTheory Set WithLp

open scoped ENNReal NNReal

namespace ProbabilityTheory

section BrokenLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def brokenLineAux (x : ℕ → E) (u : ℝ) : E :=
  ∑ j ∈ Finset.range ⌊u⌋₊, x j + (u - (⌊u⌋₊ : ℝ)) • x ⌊u⌋₊

private lemma brokenLineAux_eq_on_Icc (x : ℕ → E) (K : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (K : ℝ) ((K : ℝ) + 1)) :
    brokenLineAux x u = ∑ j ∈ Finset.range K, x j + (u - (K : ℝ)) • x K := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := Nat.cast_add_one K
    rw [brokenLineAux, ← hcast, Nat.floor_natCast, Finset.sum_range_succ, sub_self, zero_smul,
      add_zero, hcast, add_sub_cancel_left, one_smul]
  · simp [brokenLineAux, (Nat.floor_eq_iff ((Nat.cast_nonneg K).trans hu.1)).mpr ⟨hu.1, hlt⟩]

private lemma continuousOn_brokenLineAux_Icc (x : ℕ → E) :
    ∀ K : ℕ, ContinuousOn (brokenLineAux x) (Set.Icc 0 (K : ℝ))
  | 0 => by rw [Nat.cast_zero, Set.Icc_self]; exact continuousOn_singleton _ _
  | K + 1 => by
      rw [Nat.cast_add_one, ← Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg K) (by linarith)]
      refine (continuousOn_brokenLineAux_Icc x K).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      exact ContinuousOn.congr (by fun_prop) fun u hu ↦ brokenLineAux_eq_on_Icc x K hu

/-- Continuous broken-line polygonal partial-sum path in `C(unitInterval, E)` for step count `n`
and sequence `x : ℕ → E`, taking `∑ j < ⌊n * t⌋₊, x j + (n * t - ⌊n * t⌋₊) • x ⌊n * t⌋₊` at `t`. -/
noncomputable def brokenLine (n : ℕ) (x : ℕ → E) : C(unitInterval, E) where
  toFun t := ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j +
    ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) • x ⌊(n : ℝ) * (t : ℝ)⌋₊
  continuous_toFun :=
    (continuousOn_brokenLineAux_Icc x n).comp_continuous (by fun_prop) fun t ↦
      ⟨mul_nonneg (Nat.cast_nonneg n) t.property.1, mul_le_of_le_one_right
          (Nat.cast_nonneg n) t.property.2⟩

/-- Pointwise evaluation of `ProbabilityTheory.brokenLine n x` at `t : unitInterval`. -/
@[grind =]
theorem brokenLine_apply (n : ℕ) (x : ℕ → E) (t : unitInterval) :
    brokenLine n x t =
      ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j +
        ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) • x ⌊(n : ℝ) * (t : ℝ)⌋₊ := by rfl

/-- At `n = 0`, `ProbabilityTheory.brokenLine 0 x` is the zero path. -/
@[simp, grind =]
theorem brokenLine_zero_left (x : ℕ → E) : brokenLine 0 x = 0 := by
  ext t; simp [brokenLine_apply]

/-- At `0 : unitInterval`, `ProbabilityTheory.brokenLine n x 0` vanishes. -/
@[simp, grind =]
theorem brokenLine_apply_zero (n : ℕ) (x : ℕ → E) : brokenLine n x 0 = 0 := by
  simp [brokenLine_apply]

/-- At `1 : unitInterval`, `brokenLine n x 1` equals `∑ j ∈ Finset.range n, x j`. -/
@[simp, grind =]
theorem brokenLine_apply_one (n : ℕ) (x : ℕ → E) :
    brokenLine n x 1 = ∑ j ∈ Finset.range n, x j := by simp [brokenLine_apply]

/-- On `[k / n, (k + 1) / n]` (`k < n`), `brokenLine n x` coincides with the affine segment
`t ↦ ∑ j ∈ Finset.range k, x j + (n * t - k) • x k`. -/
theorem brokenLine_eq_affine_on_subinterval {n k : ℕ} (hk : k < n) (x : ℕ → E) {t : unitInterval}
    (ht₁ : (k : ℝ) / n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((k : ℝ) + 1) / n) :
    brokenLine n x t = ∑ j ∈ Finset.range k, x j + ((n : ℝ) * (t : ℝ) - k) • x k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  exact brokenLineAux_eq_on_Icc x k
    ⟨by linarith [(div_le_iff₀ hn_pos).mp ht₁], by linarith [(le_div_iff₀ hn_pos).mp ht₂]⟩

/-- Convex-combination identity for `brokenLine n x t` on `[k / n, (k + 1) / n]` (`k < n`). -/
theorem brokenLine_eq_convex_on_subinterval {n k : ℕ} (hk : k < n) (x : ℕ → E) {t : unitInterval}
    (ht₁ : (k : ℝ) / n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((k : ℝ) + 1) / n) :
    brokenLine n x t =
      (1 - ((n : ℝ) * (t : ℝ) - k)) • (∑ j ∈ Finset.range k, x j) +
        ((n : ℝ) * (t : ℝ) - k) • (∑ j ∈ Finset.range (k + 1), x j) := by
  rw [brokenLine_eq_affine_on_subinterval hk x ht₁ ht₂, Finset.sum_range_succ, smul_add,
    ← add_assoc, ← add_smul, sub_add_cancel, one_smul]

/-- Convex-combination decomposition of `brokenLine n x t` on `[k / n, (k + 1) / n]` (`k < n`),
including `0 ≤ n * t - k ≤ 1`. -/
theorem brokenLine_convex_on_subinterval {n k : ℕ} (hk : k < n) (x : ℕ → E) {t : unitInterval}
    (ht₁ : (k : ℝ) / n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((k : ℝ) + 1) / n) :
    0 ≤ (n : ℝ) * (t : ℝ) - k ∧
      (n : ℝ) * (t : ℝ) - k ≤ 1 ∧
      brokenLine n x t =
        (1 - ((n : ℝ) * (t : ℝ) - k)) • (∑ j ∈ Finset.range k, x j) +
          ((n : ℝ) * (t : ℝ) - k) • (∑ j ∈ Finset.range (k + 1), x j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  exact ⟨by linarith [(div_le_iff₀ hn_pos).mp ht₁], by linarith [(le_div_iff₀ hn_pos).mp ht₂],
    brokenLine_eq_convex_on_subinterval hk x ht₁ ht₂⟩

/-- Along `[k / n, (k + 1) / n]` (`k < n`), `dist (brokenLine n x t) y` is bounded by the maximum
of the distances from the two endpoint partial sums to `y`. -/
theorem dist_brokenLine_le_max_on_subinterval {n k : ℕ} (hk : k < n) (x : ℕ → E) (y : E)
    {t : unitInterval} (ht₁ : (k : ℝ) / n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((k : ℝ) + 1) / n) :
    dist (brokenLine n x t) y ≤
      max (dist (∑ j ∈ Finset.range k, x j) y) (dist (∑ j ∈ Finset.range (k + 1), x j) y) := by
  obtain ⟨hθ₀, hθ₁, hconv⟩ := brokenLine_convex_on_subinterval hk x ht₁ ht₂
  set θ : ℝ := (n : ℝ) * (t : ℝ) - k
  set S₀ : E := ∑ j ∈ Finset.range k, x j
  set S₁ : E := ∑ j ∈ Finset.range (k + 1), x j
  have hsub : brokenLine n x t - y = (1 - θ) • (S₀ - y) + θ • (S₁ - y) := by
    have hy : y = (1 - θ) • y + θ • y := by rw [← add_smul, sub_add_cancel, one_smul]
    rw [hconv, smul_sub, smul_sub]; nth_rw 1 [hy]; abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub]
  calc
    ‖(1 - θ) • (S₀ - y) + θ • (S₁ - y)‖
        ≤ ‖(1 - θ) • (S₀ - y)‖ + ‖θ • (S₁ - y)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖S₀ - y‖ + θ * ‖S₁ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
    _ ≤ (1 - θ) * max ‖S₀ - y‖ ‖S₁ - y‖ + θ * max ‖S₀ - y‖ ‖S₁ - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ₁))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
    _ = max ‖S₀ - y‖ ‖S₁ - y‖ := by ring

/-- Real scalar homogeneity of `brokenLine n` in the sequence `x`. -/
theorem brokenLine_smul (n : ℕ) (c : ℝ) (x : ℕ → E) :
    brokenLine n (c • x) = c • brokenLine n x := by
  ext t
  simp only [brokenLine_apply, Pi.smul_apply, smul_apply, ← Finset.smul_sum, smul_add,
    smul_comm ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) c]

/-- Exact fractional-step remainder `brokenLine n x t - ∑ j ∈ Finset.range ⌊n * t⌋₊, x j`. -/
theorem brokenLine_sub_sum_range (n : ℕ) (x : ℕ → E) (t : unitInterval) :
    brokenLine n x t - ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j =
      ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) • x ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  rw [brokenLine_apply, add_sub_cancel_left]

/-- Remainder norm bound `‖brokenLine n x t - ∑ j < ⌊n * t⌋₊, x j‖ ≤ ‖x ⌊n * t⌋₊‖`. -/
theorem norm_brokenLine_sub_sum_range_le (n : ℕ) (x : ℕ → E) (t : unitInterval) :
    ‖brokenLine n x t - ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j‖ ≤
      ‖x ⌊(n : ℝ) * (t : ℝ)⌋₊‖ := by
  have hθ₀ : 0 ≤ (n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.property.1))
  have hθ₁ : (n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
  rw [brokenLine_sub_sum_range, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₀]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ₁

/-- For `1 ≤ n` and `(t : ℝ) < 1`, `⌊n * t⌋₊ < n` and the remainder has norm at most
`‖x ⌊n * t⌋₊‖`. -/
theorem brokenLine_sub_sum_range_of_lt_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → E) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    ⌊(n : ℝ) * (t : ℝ)⌋₊ < n ∧
      ‖brokenLine n x t - ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j‖ ≤
        ‖x ⌊(n : ℝ) * (t : ℝ)⌋₊‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨(Nat.floor_lt (mul_nonneg hn_pos.le t.property.1)).mpr
      (by simpa using mul_lt_mul_of_pos_left ht hn_pos),
    norm_brokenLine_sub_sum_range_le n x t⟩

/-- When `(t : ℝ) = 1` or `n = 0`, `brokenLine n x t - ∑ j < ⌊n * t⌋₊, x j = 0`. -/
theorem brokenLine_sub_sum_range_eq_zero {n : ℕ} (x : ℕ → E) {t : unitInterval}
    (h : (t : ℝ) = 1 ∨ n = 0) :
    brokenLine n x t - ∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j = 0 := by
  rw [brokenLine_sub_sum_range]; rcases h with ht | rfl <;> simp [*]

private lemma floor_mul_div_le_aux {m n j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ⌊(j : ℝ) * n / m⌋₊ ≤ n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact Nat.floor_le_of_le <|
    (by gcongr : (j : ℝ) * n / m ≤ (m : ℝ) * n / m).trans_eq
      (mul_div_cancel_left₀ (n : ℝ) hm_pos.ne')

private lemma exists_Ico_dist_brokenLine_sum_range_le {m n j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hj : j < m) (x : ℕ → E) {s : unitInterval} (hs₁ : (j : ℝ) / m ≤ (s : ℝ))
    (hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / m) :
    let a := ⌊(j : ℝ) * n / m⌋₊
    let b := min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1)
    ∃ r, a ≤ r ∧ r ≤ b ∧
      dist (brokenLine n x s) (∑ i ∈ Finset.range a, x i) ≤ ‖∑ i ∈ Finset.Ico a r, x i‖ := by
  intro a b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have ha_le_n : a ≤ n := floor_mul_div_le_aux hm hj
  rcases eq_or_lt_of_le s.property.2 with hs_eq | hs_lt
  · have hjm : j + 1 = m := by
      have hge : m ≤ j + 1 := by exact_mod_cast (by linarith [(le_div_iff₀ hm_pos).mp (hs_eq ▸ hs₂)]
        : (m : ℝ) ≤ (j : ℝ) + 1)
      omega
    have hb_eq : b = n := by
      have hcast : (j : ℝ) + 1 = m := by exact_mod_cast hjm
      simp [b, hcast, mul_div_cancel_left₀ (n : ℝ) hm_pos.ne']
    refine ⟨n, ha_le_n, hb_eq ▸ le_rfl, ?_⟩
    rw [show s = 1 from Subtype.ext hs_eq, brokenLine_apply_one, dist_eq_norm,
      ← Finset.sum_Ico_eq_sub _ ha_le_n]
  · let q : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
    have hns_nonneg : 0 ≤ (n : ℝ) * (s : ℝ) := mul_nonneg hn_pos.le s.property.1
    have hq_lt_n : q < n :=
      (Nat.floor_lt hns_nonneg).mpr (by simpa using mul_lt_mul_of_pos_left hs_lt hn_pos)
    have ha_le_q : a ≤ q := Nat.floor_mono <| by
      linarith [mul_le_mul_of_nonneg_left hs₁ hn_pos.le,
        show (j : ℝ) * n / m = (n : ℝ) * ((j : ℝ) / m) by ring]
    have hq1_le_b : q + 1 ≤ b := le_min (Nat.succ_le_of_lt hq_lt_n) <|
      Nat.add_le_add_right (Nat.floor_mono <| by
        linarith [mul_le_mul_of_nonneg_left hs₂ hn_pos.le,
          show (n : ℝ) * (((j : ℝ) + 1) / m) = ((j : ℝ) + 1) * n / m by ring]) 1
    have hdist := dist_brokenLine_le_max_on_subinterval hq_lt_n x (∑ i ∈ Finset.range a, x i)
      ((div_le_iff₀ hn_pos).mpr (by linarith [Nat.floor_le hns_nonneg]))
      ((le_div_iff₀ hn_pos).mpr (by linarith [Nat.lt_floor_add_one ((n : ℝ) * (s : ℝ))]))
    rcases le_total
        (dist (∑ i ∈ Finset.range q, x i) (∑ i ∈ Finset.range a, x i))
        (dist (∑ i ∈ Finset.range (q + 1), x i) (∑ i ∈ Finset.range a, x i)) with hle | hle
    · rw [max_eq_right hle] at hdist
      exact ⟨q + 1, ha_le_q.trans (Nat.le_succ q), hq1_le_b, hdist.trans_eq
        (by rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ (ha_le_q.trans (Nat.le_succ q))])⟩
    · rw [max_eq_left hle] at hdist
      exact ⟨q, ha_le_q, (Nat.le_succ q).trans hq1_le_b,
        hdist.trans_eq (by rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ ha_le_q])⟩

/-- **Grid-cell excursion bound for broken-line paths**: for `1 ≤ m ≤ n` and `j < m`, setting
`a := ⌊j * n / m⌋₊` and `b := min n (⌊(j + 1) * n / m⌋₊ + 1)` gives `a ≤ b ≤ n`,
`b - a ≤ n / m + 2`, and on `[j / m, (j + 1) / m]` an index `k ≤ b - a` with
`dist (brokenLine n x t) (brokenLine n x ⟨j / m, hmem⟩) ≤ 2 * ‖∑ i ∈ Finset.Ico a (a + k), x i‖`. -/
theorem brokenLine_grid_cell_bounds {m n j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hj : j < m)
    (x : ℕ → E) (hmem : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1) :
    let a := ⌊(j : ℝ) * n / m⌋₊
    let b := min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1)
    a ≤ b ∧ b ≤ n ∧ b - a ≤ n / m + 2 ∧
      ∀ t : unitInterval, (j : ℝ) / m ≤ (t : ℝ) → (t : ℝ) ≤ ((j : ℝ) + 1) / m →
        ∃ k ≤ b - a,
          dist (brokenLine n x t) (brokenLine n x ⟨(j : ℝ) / m, hmem⟩) ≤
            2 * ‖∑ i ∈ Finset.Ico a (a + k), x i‖ := by
  intro a b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_le_b : a ≤ b :=
    le_min (floor_mul_div_le_aux hm hj)
      ((Nat.floor_mono (by gcongr; linarith)).trans (Nat.le_succ _))
  have hba : b - a ≤ n / m + 2 := by
    have hdiv_lt : (n : ℝ) / m < ((n / m : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hm_pos]
      have hmod := (Nat.div_add_mod n m).symm
      have hlt := Nat.mod_lt n hm
      exact_mod_cast (show n < (n / m + 1) * m by
        calc n = m * (n / m) + n % m := hmod
          _ < m * (n / m) + m := by omega
          _ = (n / m + 1) * m := by ring)
    have hsum_lt : ((j : ℝ) + 1) * n / m < ((a + (n / m) + 2 : ℕ) : ℝ) := by
      rw [show ((j : ℝ) + 1) * n / m = (j : ℝ) * n / m + (n : ℝ) / m by ring]
      push_cast; linarith [Nat.lt_floor_add_one ((j : ℝ) * n / m)]
    have hfl_lt := (Nat.floor_lt (by positivity)).mpr hsum_lt
    have hb_le : b ≤ ⌊((j : ℝ) + 1) * n / m⌋₊ + 1 := Nat.min_le_right _ _
    omega
  refine ⟨ha_le_b, Nat.min_le_left _ _, hba, fun t ht₁ ht₂ ↦ ?_⟩
  let s₀ : unitInterval := ⟨(j : ℝ) / m, hmem⟩
  obtain ⟨r₁, hr₁a, hr₁b, hd₁⟩ := exists_Ico_dist_brokenLine_sum_range_le hm hmn hj x ht₁ ht₂
  obtain ⟨r₂, hr₂a, hr₂b, hd₂⟩ := exists_Ico_dist_brokenLine_sum_range_le hm hmn hj x
    (le_rfl : (j : ℝ) / m ≤ (s₀ : ℝ))
    (show (s₀ : ℝ) ≤ ((j : ℝ) + 1) / m by change (j : ℝ) / m ≤ _; gcongr; linarith)
  have htri := dist_triangle_right (brokenLine n x t) (brokenLine n x s₀)
    (∑ i ∈ Finset.range a, x i)
  rcases le_total ‖∑ i ∈ Finset.Ico a r₁, x i‖ ‖∑ i ∈ Finset.Ico a r₂, x i‖ with hle | hle
  · exact ⟨r₂ - a, by omega, by rw [Nat.add_sub_of_le hr₂a]; linarith⟩
  · exact ⟨r₁ - a, by omega, by rw [Nat.add_sub_of_le hr₁a]; linarith⟩

/-- Pointwise grid-cell excursion bound at `t ∈ [j / m, (j + 1) / m]` (`1 ≤ m ≤ n`, `j < m`). -/
theorem exists_le_sub_dist_brokenLine_le_two_mul_norm_sum_Ico {m n j : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hj : j < m) (x : ℕ → E) (hmem : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1)
    {t : unitInterval} (ht₁ : (j : ℝ) / m ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((j : ℝ) + 1) / m) :
    let a := ⌊(j : ℝ) * n / m⌋₊
    let b := min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1)
    ∃ k ≤ b - a,
      dist (brokenLine n x t) (brokenLine n x ⟨(j : ℝ) / m, hmem⟩) ≤
        2 * ‖∑ i ∈ Finset.Ico a (a + k), x i‖ :=
  (brokenLine_grid_cell_bounds hm hmn hj x hmem).2.2.2 t ht₁ ht₂

end BrokenLine

section DonskerWalk

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized Donsker broken-line walk `W_n(X) : Ω → C(unitInterval, E)` given by
`ω ↦ (√n)⁻¹ • brokenLine n (fun j ↦ X j ω)` (vanishing at `n = 0`). -/
noncomputable def donskerWalk (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) : C(unitInterval, E) :=
  (√(n : ℝ))⁻¹ • brokenLine n (fun j ↦ X j ω)

/-- Definitional expansion of `ProbabilityTheory.donskerWalk`. -/
theorem donskerWalk_def (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) :
    donskerWalk n X ω = (√(n : ℝ))⁻¹ • brokenLine n (fun j ↦ X j ω) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.donskerWalk n X ω` at `t : unitInterval`. -/
@[grind =]
theorem donskerWalk_apply (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) (t : unitInterval) :
    donskerWalk n X ω t = (√(n : ℝ))⁻¹ • brokenLine n (fun j ↦ X j ω) t := by rfl

/-- At `0 : unitInterval`, `ProbabilityTheory.donskerWalk n X ω 0` vanishes. -/
@[simp, grind =]
theorem donskerWalk_apply_zero (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) : donskerWalk n X ω 0 = 0 := by
  simp [donskerWalk_apply]

end DonskerWalk

section DonskerWalkMeasurable

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- If `X j` is `μ`-a.e. measurable for every `j ≤ n`, `donskerWalk n X` is `μ`-a.e. measurable. -/
theorem aemeasurable_donskerWalk_of_le {μ : Measure Ω} {n : ℕ} {X : ℕ → Ω → E}
    (hX : ∀ j ≤ n, AEMeasurable (X j) μ) :
    AEMeasurable (donskerWalk n X) μ := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  have hfl : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) t.property.2)
  simp only [donskerWalk_apply, brokenLine_apply]
  exact ((Finset.aemeasurable_fun_sum _ fun j hj ↦
    hX j ((Finset.mem_range.mp hj).le.trans hfl)).add ((hX _ hfl).const_smul _)).const_smul _

/-- `μ`-almost everywhere measurability of `donskerWalk n X` into `C(unitInterval, E)`. -/
@[fun_prop]
theorem aemeasurable_donskerWalk {μ : Measure Ω} {n : ℕ} {X : ℕ → Ω → E}
    (hX : ∀ j, AEMeasurable (X j) μ) :
    AEMeasurable (donskerWalk n X) μ := aemeasurable_donskerWalk_of_le fun j _ ↦ hX j

/-- `ContinuousMap.evalFinset J ∘ donskerWalk n X` is `μ`-almost everywhere measurable whenever all
`X j` are `μ`-almost everywhere measurable. -/
theorem aemeasurable_evalFinset_comp_donskerWalk {μ : Measure Ω} {n : ℕ} {X : ℕ → Ω → E}
    (hX : ∀ j, AEMeasurable (X j) μ) (J : Finset unitInterval) :
    AEMeasurable (ContinuousMap.evalFinset J ∘ donskerWalk n X) μ :=
  (ContinuousMap.measurable_evalFinset J).comp_aemeasurable (aemeasurable_donskerWalk hX)

end DonskerWalkMeasurable

section WienerFDD

/-- Covariance matrix `(s, t) ↦ v * min s t` of the variance-`v` Wiener process on
`J : Finset unitInterval`. -/
def wienerCovMatrix (v : ℝ≥0) (J : Finset unitInterval) : Matrix J J ℝ :=
  Matrix.of fun s t ↦ (v : ℝ) * min (s : ℝ) (t : ℝ)

/-- Entrywise evaluation of `ProbabilityTheory.wienerCovMatrix v J`. -/
@[simp, grind =]
theorem wienerCovMatrix_apply (v : ℝ≥0) (J : Finset unitInterval) (s t : J) :
    wienerCovMatrix v J s t = (v : ℝ) * min (s : ℝ) (t : ℝ) := by rfl

/-- `wienerCovMatrix v J` is positive semidefinite for every `v : ℝ≥0` and
`J : Finset unitInterval`. -/
theorem posSemidef_wienerCovMatrix (v : ℝ≥0) (J : Finset unitInterval) :
    (wienerCovMatrix v J).PosSemidef := by
  have heq : wienerCovMatrix v J =
      (v : ℝ) • Matrix.of fun s t : J ↦ volume.real (Icc (0 : ℝ) s.val.val ∩ Icc
          (0 : ℝ) t.val.val) := by
    ext s t; simp [wienerCovMatrix, Icc_inter_Icc, s.val.property.1, t.val.property.1]
  rw [heq]
  exact (posSemidef_matrix_measure_inter (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ isCompact_Icc.measure_ne_top)).smul v.coe_nonneg

/-- Centered Gaussian finite-dimensional marginal law on `J → ℝ` with covariance matrix
`wienerCovMatrix v J`. -/
noncomputable def wienerFDD (v : ℝ≥0) (J : Finset unitInterval) : Measure (J → ℝ) :=
  (multivariateGaussian 0 (wienerCovMatrix v J)).map (MeasurableEquiv.toLp 2 (J → ℝ)).symm

/-- `wienerFDD v J` is a Gaussian measure on `J → ℝ`. -/
instance isGaussian_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    IsGaussian (wienerFDD v J) := by
  rw [wienerFDD,
    show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

/-- `wienerFDD v J` is a probability measure on `J → ℝ`. -/
instance isProbabilityMeasure_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    IsProbabilityMeasure (wienerFDD v J) :=
  IsGaussian.toIsProbabilityMeasure (wienerFDD v J)

/-- Over `∅`, `wienerFDD v ∅` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem wienerFDD_empty (v : ℝ≥0) : wienerFDD v ∅ = Measure.dirac 0 := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · rw [show s = Set.univ from Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx]; simp

/-- `WithLp.toLp 2` is measure-preserving from `wienerFDD v J` to
`multivariateGaussian 0 (wienerCovMatrix v J)`. -/
theorem measurePreserving_toLp_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    MeasurePreserving (toLp 2) (wienerFDD v J) (multivariateGaussian 0 (wienerCovMatrix v J)) where
  measurable := by fun_prop
  map_eq := by
    rw [wienerFDD, Measure.map_map]
    · simp [← MeasurableEquiv.coe_toLp]
    all_goals fun_prop

/-- Pushing `wienerFDD v J` forward along `WithLp.toLp 2` recovers
`multivariateGaussian 0 (wienerCovMatrix v J)`. -/
@[simp]
theorem map_toLp_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    (wienerFDD v J).map (toLp 2) = multivariateGaussian 0 (wienerCovMatrix v J) :=
  (measurePreserving_toLp_wienerFDD v J).map_eq

/-- Matrix quadratic-form characteristic function of `(wienerFDD v J).map (WithLp.toLp 2)` on
`EuclideanSpace ℝ J`. -/
theorem charFun_map_toLp_wienerFDD_eq_dotProduct (v : ℝ≥0) (J : Finset unitInterval)
    (ξ : EuclideanSpace ℝ J) :
    charFun ((wienerFDD v J).map (toLp 2)) ξ =
      Complex.exp (-((ξ.ofLp ⬝ᵥ (wienerCovMatrix v J).mulVec ξ.ofLp : ℝ) : ℂ) / 2) := by
  rw [map_toLp_wienerFDD, charFun_multivariateGaussian (posSemidef_wienerCovMatrix v J)]
  simp [neg_div]

/-- Double-sum characteristic function formula for `(wienerFDD v J).map (WithLp.toLp 2)` on
`EuclideanSpace ℝ J`. -/
theorem charFun_map_toLp_wienerFDD (v : ℝ≥0) (J : Finset unitInterval)
    (ξ : EuclideanSpace ℝ J) :
    charFun ((wienerFDD v J).map (toLp 2)) ξ =
      Complex.exp (-(((v : ℝ) * ∑ s : J, ∑ t : J,
        ξ.ofLp s * ξ.ofLp t * min (s : ℝ) (t : ℝ) : ℝ) : ℂ) / 2) := by
  rw [charFun_map_toLp_wienerFDD_eq_dotProduct]
  have hdot : ξ.ofLp ⬝ᵥ (wienerCovMatrix v J).mulVec ξ.ofLp =
      (v : ℝ) * ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t * min (s : ℝ) (t : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, wienerCovMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]

private lemma covariance_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (f g : (J → ℝ) → ℝ) :
    cov[f, g; wienerFDD v J] =
      cov[f ∘ ofLp, g ∘ ofLp; multivariateGaussian 0 (wienerCovMatrix v J)] := by
  rw [wienerFDD, covariance_map_equiv]; rfl

/-- Zero Bochner mean of the identity under `wienerFDD v J`. -/
@[simp]
theorem integral_id_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    ∫ x, x ∂(wienerFDD v J) = 0 := by
  rw [wienerFDD, integral_map_equiv]
  change ∫ x, (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)) x
    ∂multivariateGaussian 0 (wienerCovMatrix v J) = 0
  rw [ContinuousLinearEquiv.integral_comp_id_comm, integral_id_multivariateGaussian, map_zero]

/-- Zero expectation of coordinate evaluation `x ↦ x s` under `wienerFDD v J`. -/
@[simp]
theorem integral_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s : J) :
    ∫ x, x s ∂(wienerFDD v J) = 0 := by
  conv => enter [1, 2]; change fun x ↦ ContinuousLinearMap.proj (R := ℝ) s x
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_wienerFDD, map_zero]

/-- Coordinate covariance `cov[x ↦ x s, x ↦ x t; wienerFDD v J] = v * min s t`. -/
theorem covariance_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s t : J) :
    cov[fun x ↦ x s, fun x ↦ x t; wienerFDD v J] = (v : ℝ) * min (s : ℝ) (t : ℝ) := by
  rw [covariance_wienerFDD]
  exact (covariance_eval_multivariateGaussian (posSemidef_wienerCovMatrix v J) s t).trans
    (wienerCovMatrix_apply v J s t)

/-- Coordinate variance `Var[x ↦ x s; wienerFDD v J] = v * s`. -/
theorem variance_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s : J) :
    Var[fun x ↦ x s; wienerFDD v J] = (v : ℝ) * (s : ℝ) := by
  rw [← covariance_self (aemeasurable_id.eval s), covariance_eval_wienerFDD, min_self]

/-- Coordinate evaluation `x ↦ x s` is measure-preserving onto
`gaussianReal 0 (v * unitInterval.toNNReal s.1)`. -/
theorem measurePreserving_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s : J) :
    MeasurePreserving (fun x ↦ x s) (wienerFDD v J)
      (gaussianReal 0 (v * unitInterval.toNNReal s.val)) where
  measurable := by fun_prop
  map_eq := by
    rw [(IsGaussian.hasGaussianLaw_id.eval s).map_eq_gaussianReal, integral_eval_wienerFDD,
      variance_eval_wienerFDD]
    congr 1; ext; simp [Real.toNNReal_of_nonneg (mul_nonneg v.coe_nonneg s.val.property.1)]

/-- Marginal law of `x ↦ x s` under `wienerFDD v J`. -/
theorem map_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s : J) :
    (wienerFDD v J).map (fun x ↦ x s) = gaussianReal 0 (v * unitInterval.toNNReal s.val) :=
  (measurePreserving_eval_wienerFDD v J s).map_eq

/-- Increment evaluation `x ↦ x s - x t` is measure-preserving onto
`gaussianReal 0 (v * nndist s.1 t.1)`. -/
theorem measurePreserving_sub_eval_wienerFDD (v : ℝ≥0) (J : Finset unitInterval) (s t : J) :
    MeasurePreserving (fun x ↦ x s - x t) (wienerFDD v J)
      (gaussianReal 0 (v * nnDist s.val t.val)) where
  measurable := by fun_prop
  map_eq := by
    rw [HasGaussianLaw.map_eq_gaussianReal, variance_fun_sub, variance_eval_wienerFDD,
      variance_eval_wienerFDD, covariance_eval_wienerFDD, integral_sub]
    · congr 1
      · simp
      ext
      have hdist : ((v * nnDist s.val t.val : ℝ≥0) : ℝ) = (v : ℝ) * |(s : ℝ) - (t : ℝ)| := by
        rw [NNReal.coe_mul, coe_nnDist, Subtype.dist_eq, Real.dist_eq]
      have hvar : (v : ℝ) * (s : ℝ) - 2 * ((v : ℝ) * min (s : ℝ) (t : ℝ)) + (v : ℝ) * (t : ℝ) =
          (v : ℝ) * |(s : ℝ) - (t : ℝ)| := by
        rcases le_total (s : ℝ) (t : ℝ) with hst | hts
        · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
        · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts)]; ring
      rw [hvar, hdist, Real.toNNReal_of_nonneg (mul_nonneg v.coe_nonneg (abs_nonneg _))]
      rfl
    · exact (IsGaussian.hasGaussianLaw_id.eval s).integrable
    · exact (IsGaussian.hasGaussianLaw_id.eval t).integrable
    · exact (IsGaussian.hasGaussianLaw_id.eval s).memLp_two
    · exact (IsGaussian.hasGaussianLaw_id.eval t).memLp_two
    · exact (IsGaussian.hasGaussianLaw_id.prodMk s t).sub

end WienerFDD

end ProbabilityTheory
