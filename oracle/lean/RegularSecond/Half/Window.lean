module

public import RegularSecond.Half.FarStep
public import RegularSecond.Shared.Reduce

/-! # The noise and the blocks of bins

The noise falls short of its mean by at most the gain of the occupied bins. These are split into the
core, the shells and the far bins. -/

open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n : ℕ} {h a : ℝ} {X : Fin n → ℝ}

theorem gap_le (hf : Density f f') (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) {W : Finset ℤ}
    (hW : ∀ i, bin h a (X i) ∈ W) : 1 / (n * h) - noise f h a X ≤ gainOn f h a X W := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := sum_le_hasSum W (fun j _ => by positivity) (hasSum_noise (a := a) hh hf.sq hn X)
  have h2 : ∑ j ∈ W, (count h a X j : ℝ) = n := by
    refine (hasSum_sum_of_ne_finset_zero fun j hj => ?_).unique (hasSum_count_one h a X)
    rw [Nat.cast_eq_zero, count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hi => hj (hi ▸ hW i)
  have h3 : gainOn f h a X W = 1 / (n * h) -
      ∑ j ∈ W, (count h a X j - n * mass f h a j) ^ 2 / (n ^ 2 * h) := by
    unfold gainOn binGain
    rw [Finset.sum_sub_distrib, h2, sub_div, Finset.sum_div]
    congr 1
    field_simp
  rw [h3]
  linarith

theorem gainOn_shift (hh : 0 < h) (k u v : ℤ) : gainOn f h a X (Finset.Ico (k + u) (k + v)) =
    gainOn f h (a + k * h) X (Finset.Ico u v) := by
  unfold gainOn
  rw [← Finset.image_add_left_Ico, Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mass_shift, count_shift hh]

theorem gainOn_split {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) : gainOn f h a X (Finset.Ico u w) =
    gainOn f h a X (Finset.Ico u v) + gainOn f h a X (Finset.Ico v w) := by
  unfold gainOn
  rw [← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive u v w),
    Finset.Ico_union_Ico_eq_Ico h1 h2]

theorem gainOn_shells {b : ℕ → ℤ} (hb : Monotone b) (h0 : 0 ≤ b 0) (K : ℕ) :
    gainOn f h a X (Finset.Ico (-(b K)) (b K)) = gainOn f h a X (Finset.Ico (-(b 0)) (b 0)) +
      ∑ k ∈ Finset.range K, (gainOn f h a X (Finset.Ico (b k) (b (k + 1))) +
        gainOn f h a X (Finset.Ico (-(b (k + 1))) (-(b k)))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := hb (Nat.zero_le K)
    have h2 : b K ≤ b (K + 1) := hb (Nat.le_succ K)
    rw [Finset.sum_range_succ, ← add_assoc, ← ih,
      gainOn_split (v := -(b K)) (neg_le_neg h2) (by omega),
      gainOn_split (u := -(b K)) (v := b K) (by omega) h2]
    ring

/-- Every grid has a shift whose origin is in [0, h), and a finite block holds the sample. -/
theorem exists_block (hh : 0 < h) (a : ℝ) (X : Fin n → ℝ) (N₀ : ℤ) : ∃ (k N : ℤ), N₀ ≤ N ∧
    0 ≤ a + k * h ∧ a + k * h ≤ h ∧ ∀ i, bin h a (X i) ∈ Finset.Ico (k + -N) (k + N) := by
  set k := -⌊a / h⌋
  have h1 := Int.floor_le (a / h)
  have h2 := Int.lt_floor_add_one (a / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  have hk : (k:ℝ) = -(⌊a / h⌋ : ℝ) := by simp [k]
  refine ⟨k, |N₀| + ∑ i, |bin h a (X i) - k| + 1, ?_, ?_, ?_, fun i => ?_⟩
  · have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
      abs_nonneg (bin h a (X i) - k)
    have := le_abs_self N₀
    omega
  · rw [hk]; linarith
  · rw [hk]; linarith
  · have h3 := Finset.single_le_sum (f := fun i : Fin n => |bin h a (X i) - k|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 := abs_nonneg N₀
    have h5 := abs_le.mp (h3 : |bin h a (X i) - k| ≤ _)
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩ <;> linarith [h5.1, h5.2]

theorem sum_two_pow (K : ℕ) : ∑ k ∈ Finset.range K, (2:ℝ) ^ k ≤ 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith

end OracleCount.RegularSecond
