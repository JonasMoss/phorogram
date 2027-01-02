module

public import RegularSecond.GoalsUnit

/-! # The best weights

Among lag criteria with total weight 0 and at most K lags the largest share is
$\sqrt{1-3/((K+1)(2K+1)(2K+3))}$, whatever the density. -/

open Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- $\sum_{l\le K}(2l+1)^2$. -/
def oddSquares (K : ℕ) : ℝ := (K + 1) * (2 * K + 1) * (2 * K + 3) / 3

theorem sum_odd_sq (K : ℕ) : ∑ l ∈ Finset.range (K + 1), (2 * (l:ℝ) + 1) ^ 2 = oddSquares K := by
  induction K with
  | zero => norm_num [oddSquares]
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast [oddSquares]; ring

/-- Summation by parts: $s=\sum_{l\ge0}(2l+1)(a_l-a_{l+1})$. -/
theorem lagTotal_eq (K : ℕ) (a : ℕ → ℝ) (h : a (K + 1) = 0) :
    lagTotal K a = ∑ l ∈ Finset.range (K + 1), (2 * (l:ℝ) + 1) * (a l - a (l + 1)) := by
  have (N : ℕ) : ∑ l ∈ Finset.range (N + 1), (2 * (l:ℝ) + 1) * (a l - a (l + 1)) =
      lagTotal N a - (2 * N + 1) * a (N + 1) := by
    induction N with
    | zero => simp [lagTotal]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, lagTotal, lagTotal, Finset.sum_Icc_succ_top (by omega)]
      push_cast; ring
  rw [this, h]; ring

/-- **The bound on the share** for criteria without the linear noise. -/
theorem share_le (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (hl : ∀ l, K < l → a l = 0)
    (hs : lagTotal K a = 0) (hpos : a 1 < a 0) :
    lagShare f f' K a ≤ √(1 - 3 / ((K + 1) * (2 * K + 1) * (2 * K + 3))) := by
  set S := ∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2
  have hT : (0:ℝ) < oddSquares K := by unfold oddSquares; positivity
  have h1 := lagTotal_eq K a (hl _ (by omega))
  have h2 := sum_odd_sq K
  have h3 : S = _ := Finset.sum_range_succ' (fun l => (a l - a (l + 1)) ^ 2) K
  rw [hs, Finset.sum_range_succ'] at h1
  rw [Finset.sum_range_succ'] at h2
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun l => 2 * ((l + 1 : ℕ) : ℝ) + 1) fun l => a (l + 1) - a (l + 1 + 1)
  have h5 : ∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) * (a (l + 1) - a (l + 1 + 1)) =
      -(a 0 - a 1) := by norm_num at h1 ⊢; linarith
  rw [h5, show ∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2 = oddSquares K - 1 by
    norm_num at h2 ⊢; linarith, show ∑ l ∈ Finset.range K, (a (l + 1) - a (l + 1 + 1)) ^ 2 =
    S - (a 0 - a 1) ^ 2 by norm_num at h3 ⊢; linarith] at h4
  have hd : 0 < a 0 - a 1 := sub_pos.mpr hpos
  have hS : 0 < S := by
    have : 0 ≤ ∑ l ∈ Finset.range K, (a (l + 1) - a (l + 1 + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    norm_num at h3
    nlinarith
  rw [lagShare, hs]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt hS.le, div_le_iff₀ hS,
    show 3 / (((K:ℝ) + 1) * (2 * K + 1) * (2 * K + 3)) = 1 / oddSquares K by
      unfold oddSquares; field_simp]
  have : (a 0 - a 1) ^ 2 * oddSquares K ≤ (oddSquares K - 1) * S := by nlinarith
  rw [show (1 - 1 / oddSquares K) * S = (oddSquares K - 1) * S / oddSquares K by field_simp,
    le_div_iff₀ hT]
  exact this

/-- The weights $a_l=-((K+1)^2-l^2)/\Sigma_K$, $a_0=-2\sum_{l\ge1}a_l$. -/
def bestWeights (K l : ℕ) : ℝ :=
  if l = 0 then 2 * ∑ i ∈ Finset.Icc 1 K, ((K + 1 : ℝ) ^ 2 - (i:ℝ) ^ 2) / (oddSquares K - 1)
  else if l ≤ K then -(((K + 1 : ℝ) ^ 2 - (l:ℝ) ^ 2) / (oddSquares K - 1)) else 0

theorem bestWeights_total (K : ℕ) : lagTotal K (bestWeights K) = 0 := by
  have : ∑ l ∈ Finset.Icc 1 K, bestWeights K l =
      -∑ i ∈ Finset.Icc 1 K, ((K + 1 : ℝ) ^ 2 - (i:ℝ) ^ 2) / (oddSquares K - 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_Icc.mp hl
    simp [bestWeights, show l ≠ 0 by omega, this.2]
  rw [lagTotal, this]; simp [bestWeights]

theorem one_lt_oddSquares {K : ℕ} (hK : 0 < K) : 1 < oddSquares K := by
  have : (1:ℝ) ≤ K := by exact_mod_cast hK
  unfold oddSquares
  nlinarith [mul_nonneg (show (0:ℝ) ≤ K by positivity) (show (0:ℝ) ≤ K by positivity),
    pow_nonneg (show (0:ℝ) ≤ K by positivity) 3]

theorem bestWeights_diff {K l : ℕ} (hl : 1 ≤ l) (hK : l ≤ K) :
    bestWeights K l - bestWeights K (l + 1) = -((2 * l + 1) / (oddSquares K - 1)) := by
  have h1 : bestWeights K l = -(((K + 1 : ℝ) ^ 2 - (l:ℝ) ^ 2) / (oddSquares K - 1)) := by
    simp [bestWeights, show l ≠ 0 by omega, hK]
  have h2 : bestWeights K (l + 1) =
      -(((K + 1 : ℝ) ^ 2 - ((l + 1 : ℕ):ℝ) ^ 2) / (oddSquares K - 1)) := by
    rcases hK.eq_or_lt with rfl | h
    · simp [bestWeights]
    · simp only [bestWeights, show l + 1 ≠ 0 by omega, show l + 1 ≤ K by omega, ite_true, ite_false]
  rw [h1, h2]; push_cast; ring

theorem bestWeights_first {K : ℕ} (hK : 0 < K) : bestWeights K 0 - bestWeights K 1 = 1 := by
  have hT := one_lt_oddSquares hK
  have h1 := lagTotal_eq K (bestWeights K) (by simp [bestWeights])
  have h2 := sum_odd_sq K
  rw [bestWeights_total, Finset.sum_range_succ'] at h1
  rw [Finset.sum_range_succ'] at h2
  have h3 : ∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) *
      (bestWeights K (l + 1) - bestWeights K (l + 1 + 1)) =
      -(∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2) / (oddSquares K - 1) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [bestWeights_diff (by omega) (by have := Finset.mem_range.mp hl; omega)]
    ring
  rw [h3, show ∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2 = oddSquares K - 1 by
    norm_num at h2 ⊢; linarith, neg_div, div_self (by linarith)] at h1
  norm_num at h1 ⊢; linarith

/-- The bound is attained. -/
theorem bestWeights_share (f f' : ℝ → ℝ) {K : ℕ} (hK : 0 < K) :
    lagShare f f' K (bestWeights K) = √(1 - 3 / ((K + 1) * (2 * K + 1) * (2 * K + 3))) := by
  have hT := one_lt_oddSquares hK
  have h2 := sum_odd_sq K
  rw [Finset.sum_range_succ'] at h2
  have h3 : ∑ l ∈ Finset.range K, (bestWeights K (l + 1) - bestWeights K (l + 1 + 1)) ^ 2 =
      (∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2) / (oddSquares K - 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [bestWeights_diff (by omega) (by have := Finset.mem_range.mp hl; omega), neg_sq, div_pow]
  rw [lagShare, bestWeights_total, Finset.sum_range_succ', h3, zero_add, bestWeights_first hK,
    show ∑ l ∈ Finset.range K, (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2 = oddSquares K - 1 by
    norm_num at h2 ⊢; linarith, show 3 / (((K:ℝ) + 1) * (2 * K + 1) * (2 * K + 3)) =
      1 / oddSquares K by unfold oddSquares; field_simp, one_div, ← Real.sqrt_inv]
  congr 1
  clear h2 h3
  generalize oddSquares K = T at hT ⊢
  have h4 : T - 1 ≠ 0 := by linarith
  have h5 : T ≠ 0 := by linarith
  rw [show (T - 1) / (T - 1) ^ 2 + 1 ^ 2 + 3 * slopeRatio f f' * 0 ^ 2 = T / (T - 1) by
    field_simp; ring, inv_div]
  field_simp

/-- The best weights do give a lag rule, for the right multiple β of m/n. -/
theorem bestWeights_rule {K : ℕ} (hK : 0 < K) : LagRule K (bestWeights K)
    (-12 * ∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * bestWeights K l - bestWeights K 0) := by
  have hT := one_lt_oddSquares hK
  refine ⟨fun l hl => by simp [bestWeights, show l ≠ 0 by omega, show ¬ l ≤ K by omega], ?_, ?_⟩
  · rw [bestWeights_total]; ring
  · have : ∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * bestWeights K l < 0 := by
      refine Finset.sum_neg (fun l hl => ?_) ⟨1, by simp; omega⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      have h1' : (1:ℝ) ≤ l := by exact_mod_cast h1
      have h2' : (l:ℝ) ≤ K := by exact_mod_cast h2
      simp only [bestWeights, show l ≠ 0 by omega, h2, ite_true, ite_false]
      have : 0 < ((K + 1 : ℝ) ^ 2 - (l:ℝ) ^ 2) / (oddSquares K - 1) :=
        div_pos (by nlinarith) (by linarith)
      nlinarith [mul_pos (show (0:ℝ) < (l:ℝ) ^ 2 by positivity) this]
    linarith

end OracleCount.RegularSecond
