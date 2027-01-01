import Greedy.FewNear
import Greedy.PoolCompare

/-!
# A sample has many good places

`good_places`: for a linear density there are at least c n^(1/3) disjoint good places with probability
tending to one. The number c depends on b, on the number of spacings and on the length of a place, but
not on the spacings themselves.
-/

open MeasureTheory ProbabilityTheory Set Filter GreedyLimits OracleCount GreedyPool
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise GrownTree

/-- The places: they start at a quarter of the interval. -/
def spot (κ M : ℕ) (A : ℝ) (n j : ℕ) : ℝ := scale n/4 + 1 + A + (len κ M + 1)*j

/-- The first index of the window of a place. -/
def start (b : ℝ) (κ M : ℕ) (A : ℝ) (n j : ℕ) : ℕ := ⌊idx b n (spot κ M A n j - A)⌋₊

variable {n κ M : ℕ} {b A : ℝ}

theorem idx_quarter (hb' : b ≤ 2) (hn : 0 < n) : (n:ℝ)/16 ≤ idx b n (scale n/4) := by
  have hT := scale_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : idx b n (scale n/4) = n*(1/4 - 3*b/32) := by
    unfold idx GreedyAffine.cdf
    rw [show scale n/4/scale n = 1/4 by field_simp]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)/16 ≤ 1/4 - 3*b/32) hn'.le
  linarith

theorem idx_half (hb : 0 < b) (hn : 0 < n) : idx b n (scale n/2) ≤ n/2 := by
  have hT := scale_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : idx b n (scale n/2) = n*(1/2 - b/8) := by
    unfold idx GreedyAffine.cdf
    rw [show scale n/2/scale n = 1/2 by field_simp]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (by linarith : 1/2 - b/8 ≤ (1:ℝ)/2) hn'.le
  linarith

/-- The shape changes slowly from index to index. -/
theorem shape_slow (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hκ : 1 ≤ κ) (hT : 1 ≤ scale n) {Gs : Finset ℝ} {i j : ℕ}
    (hi : idx b n (scale n/4) ≤ i) (hij : i+j ≤ n) :
    |shape b κ Gs n (i+j) - shape b κ Gs n i| ≤ 2*high b κ*j/scale n := by
  have hT0 := scale_pos hn
  have hH : 0 ≤ high b κ := by linarith [(tol_high hb hκ).2, tol_pos hb hκ]
  obtain ⟨⟨s0, s1⟩, s2⟩ := place_spec (b := b) hn (by omega : i ≤ n)
  obtain ⟨⟨t0, t1⟩, t2⟩ := place_spec (b := b) hn hij
  set s := place b n i with hs
  set t := place b n (i+j) with ht
  push_cast at t2
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hsq : scale n/4 ≤ s := by
    by_contra hlt
    have h1 := (idx_diff (b := b) hn s (scale n/4))
    have h2 : 0 < scale n^2*((scale n/4-s)*(1 + b*((s+scale n/4)/scale n - 1)/2)) := by
      have h3 : 1/4 ≤ (s+scale n/4)/scale n := (le_div_iff₀ hT0).mpr (by linarith)
      have h4 : 0 < 1 + b*((s+scale n/4)/scale n - 1)/2 := by nlinarith
      have h5 : 0 < scale n/4-s := by linarith
      positivity
    linarith
  have hst : |t - s| ≤ 2*j/scale n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total s t with h | h
    · have := idx_low hb hb' hn hsq h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := (idx_le hb hb' hn t0 h s1).1
      have hj1 : (j:ℝ) = 0 := by linarith
      rcases h.eq_or_lt with h | h
      · rw [h, sub_self, abs_zero, zero_mul]; positivity
      · have h6 := idx_diff (b := b) hn t s
        by_cases h7 : scale n/4 ≤ t
        · have := idx_low hb hb' hn h7 h.le
          have hp : 0 < scale n^2/2*(s-t) := mul_pos (by positivity) (by linarith)
          linarith
        · have h8 := idx_low hb hb' hn le_rfl hsq
          have h9 := (idx_le hb hb' hn t0 (not_le.mp h7).le (by linarith)).1
          have hsT : s = scale n/4 := by
            by_contra hne
            have : 0 < scale n^2/2*(s-scale n/4) := mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne hsq (Ne.symm hne)))
            linarith
          have h3 : 1/4 ≤ (t+s)/scale n := (le_div_iff₀ hT0).mpr (by linarith)
          have h4 : 0 < 1 + b*((t+s)/scale n - 1)/2 := by nlinarith
          have h5 : 0 < s-t := by linarith
          have : 0 < scale n^2*((s-t)*(1 + b*((t+s)/scale n - 1)/2)) := by positivity
          linarith
  have h1 := (bump_lip (Gs := Gs) hH t s).trans (mul_le_mul_of_nonneg_left hst hH)
  unfold shape
  rw [← mul_sub, abs_mul, abs_of_pos hT0]
  refine (mul_le_mul_of_nonneg_left h1 hT0.le).trans_eq ?_
  field_simp

/-- For large n the windows lie in the middle of the interval, and windows q places apart are far
apart. B bounds all lengths in units of T². -/
theorem windows (hb : 0 < b) (hb' : b ≤ 2) (hκ : 1 ≤ κ) (hA : 0 ≤ A) {B : ℝ} (hB : 1 ≤ B) {q : ℕ} (hq : 10*B ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ scale n/(16*(len κ M+1)) ≤ (m*q:ℕ) ∧ scale n/(16*(len κ M+1)*q) ≤ m ∧
      ∀ j < m*q, 1 ≤ spot κ M A n j ∧ spot κ M A n j + len κ M + A + 1 ≤ scale n ∧
        idx b n (scale n/4) ≤ start b κ M A n j ∧ B*scale n^2 ≤ start b κ M A n j ∧
          start b κ M A n j + 2*B*scale n^2 ≤ n ∧
            ∀ i, i+q ≤ j → start b κ M A n i + 3*B*scale n^2 ≤ start b κ M A n j := by
  have hl : 0 < len κ M := by have := len_pos (M := M) hκ; linarith [(wid_big hκ).1]
  have hq0 : (0:ℝ) < q := by linarith
  filter_upwards [scale_grows.eventually_ge_atTop (16*(len κ M+1)*q), scale_grows.eventually_ge_atTop (16*(2+2*A+len κ M)),
    scale_grows.eventually_ge_atTop (32*B), eventually_gt_atTop 0] with n h1 h2 h3 hn
  have hT0 := scale_pos hn
  have hT1 : 32 ≤ scale n := by linarith
  have hD : 0 < 8*(len κ M+1)*q := by positivity
  have cub := GreedyEmpirical.cube n
  set T := scale n
  have hT2 : 1 ≤ T^2 := one_le_pow₀ (by linarith)
  have hnT : 32*B*T^2 ≤ n := by rw [← cub]; nlinarith
  refine ⟨⌊T/(8*(len κ M+1)*q)⌋₊, Nat.floor_pos.mpr ((one_le_div hD).mpr (by linarith)), ?_, ?_, fun j hj => ?_⟩
  · push_cast
    have a1 := (Nat.lt_floor_add_one (T/(8*(len κ M+1)*q))).le
    have a2 : 1 ≤ T/(16*(len κ M+1)*q) := (one_le_div (by positivity)).mpr h1
    have a3 : T/(8*(len κ M+1)*q) = 2*(T/(16*(len κ M+1)*q)) := by field_simp; norm_num
    have a4 : T/(16*(len κ M+1)) = T/(16*(len κ M+1)*q)*q := by field_simp
    rw [a4]
    exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
  · have a1 := (Nat.lt_floor_add_one (T/(8*(len κ M+1)*q))).le
    have a2 : 1 ≤ T/(16*(len κ M+1)*q) := (one_le_div (by positivity)).mpr h1
    have a3 : T/(8*(len κ M+1)*q) = 2*(T/(16*(len κ M+1)*q)) := by field_simp; norm_num
    linarith
  have a1 := Nat.floor_le (div_nonneg hT0.le hD.le)
  have a5 : (len κ M+1)*j ≤ T/8 := by
    have h4 : (j:ℝ) ≤ (⌊T/(8*(len κ M+1)*q)⌋₊:ℝ)*q := by exact_mod_cast hj.le
    have h5 := mul_le_mul_of_nonneg_right a1 hq0.le
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (by linarith : 0 ≤ len κ M+1)
    refine h6.trans_eq ?_
    field_simp
  have a6 : 0 ≤ (len κ M+1)*j := by positivity
  have hs : spot κ M A n j = T/4 + 1 + A + (len κ M+1)*j := rfl
  have s0 : T/4 + 1 ≤ spot κ M A n j - A := by rw [hs]; linarith
  have s1 : spot κ M A n j - A ≤ T/2 := by rw [hs]; linarith
  have i0 := idx_low hb hb' hn (s := T/4) le_rfl (by linarith : T/4 ≤ spot κ M A n j - A)
  have i1 := (idx_le hb hb' hn (by linarith) s1 (by linarith)).1
  have i2 := idx_quarter hb' hn
  have i3 := idx_half hb hn
  have i4 : T^2/2*1 ≤ T^2/2*(spot κ M A n j - A - T/4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hT22 : 2 ≤ T^2/2 := by nlinarith
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have f1 : (start b κ M A n j : ℝ) ≤ idx b n (spot κ M A n j - A) := Nat.floor_le (by linarith)
  have f2 : idx b n (spot κ M A n j - A) < start b κ M A n j + 1 := Nat.lt_floor_add_one _
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun i hij => ?_⟩
  have hij' : (i:ℝ) + q ≤ j := by exact_mod_cast hij
  have hsi : spot κ M A n i = T/4 + 1 + A + (len κ M+1)*i := rfl
  have b1 : 10*B ≤ spot κ M A n j - A - (spot κ M A n i - A) := by
    have h4 := mul_le_mul_of_nonneg_left (by linarith : 10*B ≤ (j:ℝ)-i) (by linarith : 0 ≤ len κ M+1)
    have h5 : 0 ≤ len κ M*(10*B) := by positivity
    rw [hs, hsi]; linarith
  have b0 : 0 ≤ (len κ M+1)*i := by positivity
  have b2 := idx_low hb hb' hn (s := spot κ M A n i - A) (by rw [hsi]; linarith) (by linarith : spot κ M A n i - A ≤ spot κ M A n j - A)
  have b3 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ T^2/2)
  have b4 := (idx_le hb hb' hn le_rfl (by rw [hsi]; linarith : 0 ≤ spot κ M A n i - A) (by linarith)).1
  rw [(idx_ends hn).1, sub_zero] at b4
  have f3 : (start b κ M A n i : ℝ) ≤ idx b n (spot κ M A n i - A) := Nat.floor_le b4
  have b5 : T^2 ≤ B*T^2 := le_mul_of_one_le_left (by positivity) hB
  linarith

end GreedyFew
