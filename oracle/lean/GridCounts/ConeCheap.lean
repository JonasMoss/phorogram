module
public import GridCounts.ConeFit

/-! # The unpriced energy between two buffer knots

Lemma 1 of oracle/notes/ratio-one-general.md, step 3. The target is close
to a line in slope. The comparator bounds the priced cost. Grid separation
bounds the subsidy on any edge by a multiple of the width, so the total
subsidy is small independently of the number of knots.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {q W : ℝ → ℝ} {S : Set ℝ} {t price mesh : ℝ}

theorem NearLine.dist (hq : NearLine q) (a b : ℝ) :
    (1-1/10^13)*|a-b| ≤ |q a-q b| ∧ |q a-q b| ≤ (1+1/10^13)*|a-b| := by
  obtain ⟨s, hs, he⟩ := hq.slope
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (he b a)
  rw [abs_mul, hs, one_mul] at h
  exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩

theorem NearLine.lip (hq : NearLine q) (a b : ℝ) :
    |q a-q b| ≤ 11/10 * |a-b| :=
  (hq.dist a b).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem NearLine.bias_bounds (hq : NearLine q) {a b : ℝ} (hab : a < b) :
    (1 - 1/10^12) * (b-a)^3 / 12 ≤ targetBias q a b ∧
      targetBias q a b ≤ (1 + 1/10^12) * (b-a)^3 / 12 := by
  apply targetBias_bounds hq.cont hab
  intro x _ y _
  have h := hq.dist x y
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) h.1 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [mul_pow, sq_abs, sq_abs] at hl hu
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem Spike.comparatorData (hs : Spike S W t) (hq : NearLine q)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11) (hp : price ≤ 1/10^26) :
    ComparatorData S (fee W q price) W t price := by
  refine ⟨hs.site, hs.centre, ⟨?_, hs.high⟩, hd, hs.buffer, hp, ?_⟩
  · norm_num
    exact hs.low
  · intro a _ b _ hab
    exact add_le_add_left (add_le_add_right (hq.bias_bounds hab).2 _) _

end OracleCount.GridCone
