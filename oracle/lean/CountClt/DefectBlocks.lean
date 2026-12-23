module

public import CountClt.Stops
import Mathlib.Tactic

/-! # Blocks for windows

Windows of length at least b n^{-1/3} consist of blocks with lengths between b n^{-1/3} and
2b n^{-1/3} (`exists_blocks`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- An empty interval has no bins. -/
theorem IsWin.empty (hw : IsWin win) (u : ℝ) (w : Batch) : win f n u u w = 0 := by
  have h : winCounts f n u u w = {0} := by
    have hP {P : Bins} (h : PartOn u u P) : P = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      obtain ⟨h1, h2, h3⟩ := h.proper e he
      linarith
    ext m
    simp only [winCounts, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hm
      obtain ⟨P, h1, -, h3⟩ := hm 1 one_pos
      rw [← h3, hP h1]; simp [occ]
    · rintro rfl ε hε
      exact ⟨∅, .empty u, fun Q hQ => by rw [hP hQ]; linarith, by simp [occ]⟩
  rcases hw with rfl | rfl <;> simp [winLo, winHi, h]

/-- An increasing list of numbers. -/
theorem steps_mono {s : ℕ → ℕ} {K : ℕ} (hs : ∀ a < K, s a < s (a+1)) {a a' : ℕ} (h : a ≤ a')
    (h' : a' ≤ K) : s a ≤ s a' := by
  induction a', h using Nat.le_induction with
  | base => rfl
  | succ a' h ih => exact (ih (by omega)).trans (hs a' (by omega)).le

/-- Windows of length at least b n^{-1/3} consist of blocks. -/
theorem exists_blocks (hn : 0 < n) (hb : 0 < b) (K : ℕ) (z : ℕ → ℝ) (h0 : 0 ≤ z 0) (h1 : z K ≤ 1)
    (hz : ∀ a < K, b ≤ (n:ℝ)^(1/3:ℝ)*(z (a+1) - z a)) :
    ∃ (N : ℕ) (y : ℕ → ℝ) (s : ℕ → ℕ), (∀ j < N, IsBlock n b (y j) (y (j+1))) ∧ s 0 = 0 ∧ s K = N ∧
      (∀ a < K, s a < s (a+1)) ∧ ∀ a ≤ K, y (s a) = z a := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  induction K with
  | zero => exact ⟨0, fun _ => z 0, fun _ => 0, by simp, rfl, rfl, by simp, by simp⟩
  | succ K ih =>
    set T := (n:ℝ)^(1/3:ℝ) with hT
    have hK : z K < z (K+1) := by
      linarith [pos_of_mul_pos_right (hb.trans_le (hz K K.lt_succ_self)) hT0.le]
    obtain ⟨N, y, s, hy, s0, sK, smono, ys⟩ := ih (hK.le.trans h1) fun a ha => hz a (by omega)
    have eN : y N = z K := by rw [← sK]; exact ys K le_rfl
    have hge : 0 ≤ z K := by
      have e0 := ys 0 (Nat.zero_le _)
      rw [s0] at e0
      rw [← eN]; exact (h0.trans e0.ge).trans (row_mono hy hb (Nat.zero_le N) le_rfl)
    let L := z (K+1) - z K
    have hL : 0 < L := sub_pos.mpr hK
    let m := ⌊T*L/b⌋₊
    have hm1 : 1 ≤ m := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one, le_div_iff₀ hb, one_mul]; exact hz K K.lt_succ_self
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
    have hm2 : m*b ≤ T*L := by
      rw [← le_div_iff₀ hb]; exact Nat.floor_le (by positivity)
    have hm3 : T*L ≤ 2*b*m := by
      have h3 : T*L/b < m+1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hb] at h3
      have : (1:ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    let y' (j : ℕ) : ℝ := if j ≤ N then y j else z K + ((j:ℝ) - N)*(L/m)
    have y1 (j) (hj : j ≤ N) : y' j = y j := ite_eq_left hj
    have y2 (j) (hj : N ≤ j) : y' j = z K + ((j:ℝ) - N)*(L/m) := by
      rcases hj.eq_or_lt with rfl | h
      · rw [y1 _ le_rfl, eN]; ring
      · exact ite_eq_right h.not_ge
    let s' (a : ℕ) : ℕ := if a ≤ K then s a else N + m
    have s1 (a) (ha : a ≤ K) : s' a = s a := ite_eq_left ha
    have s2 : s' (K+1) = N + m := ite_eq_right (by omega)
    have sle (a) (ha : a ≤ K) : s a ≤ N := sK ▸ steps_mono smono ha le_rfl
    refine ⟨N+m, y', s', fun j hj => ?_, by rw [s1 0 (Nat.zero_le _), s0], s2, fun a ha => ?_,
      fun a ha => ?_⟩
    · rcases lt_or_ge j N with h | h
      · rw [y1 j h.le, y1 (j+1) h]; exact hy j h
      · rw [y2 j h, y2 (j+1) (by omega)]
        have e1 : (z K + (((j+1:ℕ):ℝ) - N)*(L/m)) - (z K + ((j:ℝ) - N)*(L/m)) = L/m := by
          push_cast; ring
        have h3 : (0:ℝ) ≤ (j:ℝ) - N := sub_nonneg.mpr (by exact_mod_cast h)
        have h4 : ((j+1:ℕ):ℝ) - N ≤ m := by
          have : ((j+1:ℕ):ℝ) ≤ ((N+m:ℕ):ℝ) := by exact_mod_cast hj
          push_cast at this ⊢; linarith
        have h5 : (((j+1:ℕ):ℝ) - N)*(L/m) ≤ L := by
          calc _ ≤ (m:ℝ)*(L/m) := by gcongr
            _ = L := by field_simp
        refine ⟨by positivity, ?_, ?_, ?_⟩
        · calc _ ≤ z K + L := by gcongr
            _ = z (K+1) := by simp only [L]; ring
            _ ≤ 1 := h1
        · rw [e1, ← mul_div_assoc, le_div_iff₀ hm0]; linarith
        · rw [e1, ← mul_div_assoc, div_le_iff₀ hm0]; exact hm3
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
      · rw [s1 a h.le, s1 (a+1) h]; exact smono a h
      · rw [s1 a le_rfl, s2, sK]; omega
    · rcases Nat.le_succ_iff.mp ha with h | rfl
      · rw [s1 a h, y1 _ (sle a h)]; exact ys a h
      · rw [s2, y2 _ (by omega)]
        push_cast; simp only [L]; field_simp; ring

end OracleCount.CLT
