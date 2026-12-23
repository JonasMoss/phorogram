module

public import Tolerance.NetTree
import Mathlib.Tactic

/-! # The number of split cells

A cell is split if its level is below N₀, or if it contains a knot and the curve varies by more than
one in it. At each level the number of the latter cells is at most the number of knots, and at most
the energy divided by 2^j. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {u : ℝ → ℝ} {E : ℝ} {P : Finset ℝ} {N₀ : ℕ}

/-- The curve varies by more than one in the cell. -/
def Osc (u : ℝ → ℝ) (j i : ℕ) : Prop :=
  ∃ s ∈ Icc (dy j i) (dy j (i+1)), ∃ t ∈ Icc (dy j i) (dy j (i+1)), 1 < |u s - u t|

/-- The cell has a knot in its interior. -/
def Knot (P : Finset ℝ) (j i : ℕ) : Prop := ∃ p ∈ P, p ∈ Ioo (dy j i) (dy j (i+1))

/-- The rule. -/
def Rule (u : ℝ → ℝ) (P : Finset ℝ) (N₀ : ℕ) (j i : ℕ) : Prop :=
  j < N₀ ∨ (Knot P j i ∧ Osc u j i)

theorem dy_mono (j : ℕ) {i k : ℕ} (h : i ≤ k) : dy j i ≤ dy j k := by
  unfold dy; gcongr

theorem dy_sep (j : ℕ) {i k : ℕ} (h : i ≠ k) : dy j (i+1) ≤ dy j k ∨ dy j (k+1) ≤ dy j i := by
  rcases lt_or_gt_of_ne h with h | h
  · exact .inl (dy_mono j h)
  · exact .inr (dy_mono j h)

open Classical in
theorem osc_card (hu : HasEnergyOn u 0 1 E) (j : ℕ) :
    (((Finset.range (2^j)).filter (Osc u j)).card : ℝ) * 2^j ≤ E := by
  let S := (Finset.range (2^j)).filter (Osc u j)
  have hS (i : S) : ∃ s t, dy j i ≤ s ∧ s < t ∧ t ≤ dy j (i+1) ∧ 1 < |u t - u s| := by
    obtain ⟨s, hs, t, ht, h⟩ := (Finset.mem_filter.mp i.2).2
    rcases lt_trichotomy s t with h1 | h1 | h1
    · exact ⟨s, t, hs.1, h1, ht.2, by rwa [abs_sub_comm]⟩
    · rw [h1, sub_self, abs_zero] at h; linarith
    · exact ⟨t, s, ht.1, h1, hs.2, h⟩
  choose s t h1 h2 h3 h4 using hS
  have hd : DisjointIntervals 0 1 s t := by
    refine ⟨fun i => (dy_mem (j := j) ?_).1.trans (h1 i), h2, fun i => (h3 i).trans
      (dy_mem (j := j) ?_).2, fun i k hik => ?_⟩
    · exact (Finset.mem_range.mp (Finset.mem_filter.mp i.2).1).le
    · exact Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    · have : (i:ℕ) ≠ k := fun h => hik (Subtype.ext h)
      exact (dy_sep j this).imp (fun h => (h3 i).trans (h.trans (h1 k)))
        fun h => (h3 k).trans (h.trans (h1 i))
  have h5 := hu.bound hd
  refine le_trans ?_ h5
  have h6 : ∀ i : S, (2:ℝ)^j ≤ (u (t i) - u (s i))^2/(t i - s i) := by
    intro i
    have h7 : 0 < t i - s i := sub_pos.mpr (h2 i)
    have h8 : t i - s i ≤ 1/2^j := by have := h1 i; have := h3 i; rw [dy_succ] at this; linarith
    rw [le_div_iff₀ h7]
    have h9 : 1 ≤ (u (t i) - u (s i))^2 := by
      rw [← sq_abs]; nlinarith [h4 i]
    calc (2:ℝ)^j*(t i - s i) ≤ 2^j*(1/2^j) := by gcongr
      _ = 1 := by field_simp
      _ ≤ _ := h9
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h6 i)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]

open Classical in
theorem knot_card (P : Finset ℝ) (j : ℕ) :
    ((Finset.range (2^j)).filter (Knot P j)).card ≤ P.card := by
  have hS (i : ℕ) (hi : i ∈ (Finset.range (2^j)).filter (Knot P j)) :
    ∃ p ∈ P, p ∈ Ioo (dy j i) (dy j (i+1)) := (Finset.mem_filter.mp hi).2
  choose! p h1 h2 using hS
  refine Finset.card_le_card_of_injOn p h1 fun i hi k hk h => ?_
  by_contra hne
  have h3 := h2 i hi
  have h4 := h2 k hk
  rw [← h] at h4
  rcases dy_sep j hne with h5 | h5
  · linarith [h3.2, h4.1]
  · linarith [h3.1, h4.2]

theorem half_sum (hu : HasEnergyOn u 0 1 E) (j : ℕ) :
    (∑ i ∈ Finset.range (2^j), halfJump u j i^2) * 2^j ≤ E := by
  have hm (i : ℕ) : dy (j+1) (2*i+1) - dy j i = 1/2^(j+1) := by
    rw [dy_mid, dy_succ, pow_succ]; field_simp; ring
  have hd : DisjointIntervals 0 1 (fun i : Fin (2^j) => dy j i)
      (fun i : Fin (2^j) => dy (j+1) (2*i+1)) := by
    have h1 (i : ℕ) : dy (j+1) (2*i+1) ≤ dy j (i+1) := by
      rw [dy_mid]; linarith [dy_lt j i]
    refine ⟨fun i => (dy_mem (j := j) i.2.le).1, fun i => ?_, fun i =>
      (h1 i).trans (dy_mem (j := j) i.2).2, fun i k hik => ?_⟩
    · rw [dy_mid]; linarith [dy_lt j i]
    · have : (i:ℕ) ≠ k := fun h => hik (Fin.ext h)
      exact (dy_sep j this).imp (h1 i).trans (h1 k).trans
  have h5 := hu.bound hd
  rw [← Fin.sum_univ_eq_sum_range (fun i => halfJump u j i^2), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h5
  rw [hm, halfJump, sq_abs, div_div_eq_mul_div, div_one]
  gcongr
  · norm_num
  · omega

/-- The cost of any set of cells of one level. -/
theorem set_cost (hu : HasEnergyOn u 0 1 E) {j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (2^j))
    {M R : ℝ} (hM : S.card ≤ M) (hR : 1 ≤ R) :
    ∑ i ∈ S, nodeCost u j i ≤ M*(39+log R) + 4*E/(R*2^j) := by
  have hR0 : 0 < R := by linarith
  have h8 : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h1 (i : ℕ) : nodeCost u j i ≤ (39+log R) + 4/R*halfJump u j i^2 := by
    have := log_cost (Δ := halfJump u j i) hR
    unfold nodeCost
    have e : 4*halfJump u j i^2/R = 4/R*halfJump u j i^2 := by ring
    linarith
  have h2 : ∑ i ∈ S, halfJump u j i^2 ≤ E/2^j := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (half_sum hu j)
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  calc ∑ i ∈ S, nodeCost u j i ≤ ∑ i ∈ S, ((39+log R) + 4/R*halfJump u j i^2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = S.card*(39+log R) + 4/R*∑ i ∈ S, halfJump u j i^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ M*(39+log R) + 4/R*(E/2^j) := by
        have := log_nonneg hR
        gcongr
    _ = _ := by field_simp

theorem levelCost_eq (Sp : ℕ → ℕ → Prop) [∀ j, DecidablePred (Sp j)] (j : ℕ) :
    levelCost u Sp 0 0 j = ∑ i ∈ (Finset.range (2^j)).filter (Sp j), nodeCost u j i := by
  unfold levelCost
  rw [zero_mul, zero_add, one_mul, zero_add, Finset.sum_filter, ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp_all

/-- Levels below N₀. -/
theorem level_low (hu : HasEnergyOn u 0 1 E) {j : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    levelCost u (Rule u P N₀) 0 0 j ≤ 2^j*(39+log R) + 4*E/(R*2^j) := by
  classical
  rw [levelCost_eq]
  refine set_cost hu (Finset.filter_subset _ _) ?_ hR
  have := Finset.card_filter_le (Finset.range (2^j)) (Rule u P N₀ j)
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- The other levels, with the number of knots. -/
theorem level_mid (hu : HasEnergyOn u 0 1 E) {j : ℕ} (hj : N₀ ≤ j) {R : ℝ} (hR : 1 ≤ R) :
    levelCost u (Rule u P N₀) 0 0 j ≤ P.card*(39+log R) + 4*E/(R*2^j) := by
  classical
  rw [levelCost_eq]
  refine set_cost hu (Finset.filter_subset _ _) ?_ hR
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card fun i hi => ?_) (knot_card P j))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h1, (h2.resolve_left (by omega)).1⟩

/-- The other levels, with the energy. -/
theorem level_high (hu : HasEnergyOn u 0 1 E) {j : ℕ} (hj : N₀ ≤ j) :
    levelCost u (Rule u P N₀) 0 0 j ≤ 43*E/2^j := by
  classical
  rw [levelCost_eq]
  have h1 : (((Finset.range (2^j)).filter (Rule u P N₀ j)).card:ℝ) ≤ E/2^j := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card fun i hi => ?_)) (by positivity)) (osc_card hu j)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h1, (h2.resolve_left (by omega)).2⟩
  refine (set_cost hu (Finset.filter_subset _ _) h1 le_rfl).trans (le_of_eq ?_)
  rw [log_one]; ring

end OracleCount.Tolerance
