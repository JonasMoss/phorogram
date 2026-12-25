module

public import Mathlib

/-!
# Sequences that are at most C exp(-c n^(1/6))

Such bounds are stable under finite sums, under a factor √n, and under a change of finitely many
terms if the sequence is bounded by one.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

/-- `p n ≤ C exp(-c n^(1/6))` for all `n`, for some constants. -/
def Small (p : ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, p n ≤ C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

variable {p q : ℕ → ℝ}

theorem Small.of_le (h : Small q) (hp : ∀ n, p n ≤ q n) : Small p := by
  obtain ⟨C, c, hc, h⟩ := h
  exact ⟨C, c, hc, fun n => (hp n).trans (h n)⟩

theorem small_zero : Small fun _ => 0 := ⟨0, 1, one_pos, fun n => by simp⟩

theorem Small.add (hp : Small p) (hq : Small q) : Small fun n => p n + q n := by
  obtain ⟨C, c, hc, h⟩ := hp
  obtain ⟨D, d, hd, k⟩ := hq
  refine ⟨|C| + |D|, min c d, lt_min hc hd, fun n => (add_le_add (h n) (k n)).trans ?_⟩
  have h1 : 0 ≤ (n : ℝ) ^ (1/6 : ℝ) := by positivity
  rw [add_mul]
  gcongr
  exacts [le_abs_self C, min_le_left _ _, le_abs_self D, min_le_right _ _]

theorem Small.sum {ι : Type*} (s : Finset ι) {p : ι → ℕ → ℝ} (h : ∀ i ∈ s, Small (p i)) :
    Small fun n => ∑ i ∈ s, p i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Finitely many terms do not matter. -/
theorem Small.of_eventually (hq : Small q) (h1 : ∀ n, p n ≤ 1) (h : ∀ᶠ n in atTop, p n ≤ q n) :
    Small p := by
  obtain ⟨C, c, hc, k⟩ := hq
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  refine ⟨max C (Real.exp (c * (m : ℝ) ^ (1/6 : ℝ))), c, hc, fun n => ?_⟩
  rcases le_total m n with hn | hn
  · refine ((hm n hn).trans (k n)).trans ?_
    gcongr; exact le_max_left _ _
  · calc p n ≤ Real.exp (c * (m : ℝ) ^ (1/6 : ℝ)) * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ))) := by
          rw [← Real.exp_add]
          refine (h1 n).trans (Real.one_le_exp ?_)
          have : (n : ℝ) ^ (1/6 : ℝ) ≤ (m : ℝ) ^ (1/6 : ℝ) := by gcongr
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A factor √n does not matter. -/
theorem small_sqrt (A : ℝ) {c : ℝ} (hc : 0 < c) : ∃ q, Small q ∧ ∀ᶠ n : ℕ in atTop,
    A * √n * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ))) ≤ q n := by
  refine ⟨fun n => |A| * Real.exp (-(c / 2 * (n : ℝ) ^ (1/6 : ℝ))), ⟨|A|, c / 2, by positivity,
    fun n => le_rfl⟩, ?_⟩
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (c / 2) (half_pos hc)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually_le_const one_pos] with n h2
  simp only [Function.comp] at h2
  have h3 : √(n : ℝ) = ((n : ℝ) ^ (1/6 : ℝ)) ^ (3 : ℝ) := by
    rw [← Real.rpow_mul n.cast_nonneg, Real.sqrt_eq_rpow]; norm_num
  have h4 : Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ))) =
      Real.exp (-(c / 2) * (n : ℝ) ^ (1/6 : ℝ)) * Real.exp (-(c / 2 * (n : ℝ) ^ (1/6 : ℝ))) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3, h4]
  calc _ = A * ((((n : ℝ) ^ (1/6 : ℝ)) ^ (3 : ℝ) * Real.exp (-(c / 2) * (n : ℝ) ^ (1/6 : ℝ))) *
        Real.exp (-(c / 2 * (n : ℝ) ^ (1/6 : ℝ)))) := by ring
    _ ≤ |A| * (1 * Real.exp (-(c / 2 * (n : ℝ) ^ (1/6 : ℝ)))) := by
        gcongr; exact le_abs_self A
    _ = _ := by rw [one_mul]

end Rigid
