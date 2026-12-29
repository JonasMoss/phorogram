module
public import GridCounts.WindowWeightLevel
import Mathlib.Tactic

/-! # One cutoff for all lengths and levels

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Once the lattice
correction is small, one choice of c works for every Y ≥ 1. Taking
Y = 1 gives the contraction by a factor 1/16 at the lowest level.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {C B : ℝ}

private theorem cutoff_const (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ C*(3+4*√B)*c ≤ 1/16 := by
  let q := C*(3+4*√B)
  have hq : 0 ≤ q := by unfold q; positivity
  refine ⟨min 1 (1/16/(q+1)), by positivity, min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hq).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < q+1)]
  linarith

private theorem level_const {c Y r : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hc2 : C*(3+4*√B)*c ≤ 1/16) (hY : 1 ≤ Y) (hr : r ≤ c) :
    C*(2*(c*Y)^2*√(c*Y) + 4*√B*(c*Y) + r*Y) ≤ Y^2*√Y/16 := by
  have hpY := zero_lt_one.trans_le hY
  have hs : 1 ≤ √Y := by simpa using sqrt_le_sqrt hY
  have hy : Y ≤ Y^2*√Y := by
    refine (show Y ≤ Y^2 by nlinarith).trans ?_
    exact le_mul_of_one_le_right (by positivity) hs
  have hq : (c*Y)^2*√(c*Y) ≤ c*(Y^2*√Y) := by
    rw [mul_pow, ← mul_assoc c]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (show c^2 ≤ c by nlinarith) (sq_nonneg _))
      (sqrt_le_sqrt (mul_le_of_le_one_left hpY.le hc1)) (sqrt_nonneg _) (by positivity)
  calc
    _ ≤ C*(2*(c*(Y^2*√Y)) + 4*√B*(c*(Y^2*√Y)) + c*(Y^2*√Y)) := by
      rw [mul_assoc 2 ((c*Y)^2)]
      gcongr
    _ = C*(3+4*√B)*c*(Y^2*√Y) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ Y^2*√Y) using 1
      ring

/-- For a fixed transition constant C and price bound B, choose a
common cutoff c. The lattice condition is automatic for t = 0. The
range is empty when the cutoff is shorter than a grid interval. -/
theorem weighted_level_cutoff (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {L D t w Y a : ℝ}, 1 ≤ L → 0 ≤ D → 0 ≤ t →
        0 < w → w ≤ 1 → L*w^2*√w = 1 → 1 ≤ Y → D ≤ B*w^3 →
        t*L*√w*(3+log L) ≤ c → 0 < a → a ≤ c*Y*w →
        ∀ {P : ℕ → ℝ},
          (∀ j ∈ range ⌊L*(c*Y*w)⌋₊, P (j+1) ≤ transitionBound C D t a (((j+1:ℕ):ℝ)/L)) →
          ∑ j ∈ range ⌊L*(c*Y*w)⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L) ≤ Y^2*√Y/16 / √a := by
  obtain ⟨c,hc,hc1,hc2⟩ := cutoff_const hC B
  refine ⟨c,hc,hc1,?_⟩
  intro L D t w Y a hL hD ht hw hw1 hscale hY hprice hr ha hax P hP
  by_cases hX : 1 ≤ L*(c*Y*w)
  · exact (weighted_level_row hL hC hD ht hw hw1 hscale hc hc1 hY hprice ha hax hX hP).trans
      (div_le_div_of_nonneg_right (level_const hC hc hc1 hc2 hY hr) (sqrt_nonneg _))
  · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge hX),range_zero,sum_empty]
    have hpY := zero_lt_one.trans_le hY
    positivity

end OracleCount.GridCone
