module

public import WeakTrend.Tot
import Mathlib.Tactic

/-! # Visits of the counting path to zero

The path starts at a. In each cell it goes up by the number of observations and down by 1. `At0 a k`:
it is at 0 after k cells. `First a k`: this is its first visit after the start.

* `first_markov`: after the first visit the path is a new path that starts at 0.
* `hit_low`: a lower bound for the probability of a visit in the first m cells, from the mean number
  of visits. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- 1 if p holds, else 0. -/
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases hp : p <;> simp [ind, hp]

/-- The path is at 0 after k cells. -/
def At0 (a : ℤ) (k : ℕ) (l : List ℕ) : Prop := ((l.take k).sum : ℤ) + a = k

/-- This is the first visit after the start. -/
def First (a : ℤ) (k : ℕ) (l : List ℕ) : Prop := 0 < k ∧ At0 a k l ∧ ∀ i, 0 < i → i < k → ¬ At0 a i l

/-- The weight of all paths with j cells and j observations. -/
def W (j : ℕ) : ℝ := (j:ℝ)^j/j.factorial

/-- The weight of the paths with a first visit after j cells. -/
def F (a : ℤ) (j : ℕ) : ℝ := tot j ((j:ℤ)-a).toNat fun l => ind (First a j l)

variable {a : ℤ} {j k m M N r : ℕ} {l : List ℕ} {ψ : List ℕ → ℝ}

theorem W_pos (j : ℕ) : 0 < W j := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp [W]
  · unfold W; positivity

theorem W_eq (j : ℕ) : W j = tot j j fun _ => 1 := (tot_one j j).symm

theorem F_nonneg (a : ℤ) (j : ℕ) : 0 ≤ F a j := tot_nonneg fun _ => ind_nonneg _

theorem at0_take (h : k ≤ j) : At0 a k (l.take j) ↔ At0 a k l := by
  rw [At0, At0, List.take_take, min_eq_left h]

theorem first_take : First a j (l.take j) ↔ First a j l := by
  unfold First
  rw [at0_take le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h => by rw [at0_take h.le]

/-- Only one number of observations is possible at a visit. -/
theorem tot_at0 {h : ℕ} (hh : (h:ℤ) + a ≠ j) {φ : List ℕ → ℝ} (hφ : ∀ l, ¬ At0 a j l → φ l = 0) :
    tot j h φ = 0 := by
  rw [← tot_zero (M := j) (r := h)]
  refine tot_congr fun l h1 h2 => hφ l ?_
  rw [At0, List.take_of_length_le h1.le, h2]; exact hh

theorem cut_at0 (hr : (r:ℤ) + a = j + N) {φ : List ℕ → ℝ} (hφ : ∀ l, ¬ At0 a j l → φ l = 0) :
    tot (j+N) r (fun l => φ (l.take j) * ψ (l.drop j)) = tot j ((j:ℤ)-a).toNat φ * tot N N ψ := by
  rw [tot_cut]
  by_cases h0 : 0 ≤ (j:ℤ) - a
  · rw [sum_eq_single ((j:ℤ)-a).toNat]
    · congr 2; omega
    · intro h _ hne; rw [tot_at0 (by omega) hφ, zero_mul]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [tot_at0 (h := ((j:ℤ)-a).toNat) (by omega) hφ, zero_mul]
    exact sum_eq_zero fun h _ => by rw [tot_at0 (by omega) hφ, zero_mul]

/-- **After the first visit the path starts again.** -/
theorem first_markov (hr : (r:ℤ) + a = j + N) (ψ : List ℕ → ℝ) :
    tot (j+N) r (fun l => ind (First a j l) * ψ (l.drop j)) = F a j * tot N N ψ := by
  rw [F, ← cut_at0 (φ := fun l => ind (First a j l)) hr fun l h => ind_false fun h' => h h'.2.1]
  exact tot_congr fun l _ _ => by rw [ind_congr first_take]

theorem at0_markov (hr : (r:ℤ) + a = j + N) (ψ : List ℕ → ℝ) :
    tot (j+N) r (fun l => ind (At0 a j l) * ψ (l.drop j)) =
      tot j ((j:ℤ)-a).toNat (fun l => ind (At0 a j l)) * tot N N ψ := by
  rw [← cut_at0 (φ := fun l => ind (At0 a j l)) hr fun l h => ind_false h]
  exact tot_congr fun l _ _ => by rw [ind_congr (at0_take le_rfl)]

/-- The weight of the paths that are at 0 after k cells. -/
theorem tot_visit (hr : (r:ℤ) + a = k + N) : tot (k+N) r (fun l => ind (At0 a k l)) =
    (if 0 ≤ (k:ℤ) - a then (k:ℝ)^((k:ℤ)-a).toNat/((k:ℤ)-a).toNat.factorial else 0) * W N := by
  have h := at0_markov hr (fun _ => 1)
  simp only [mul_one] at h
  rw [h, W_eq]
  congr 1
  split_ifs with h0
  · rw [← tot_one]
    exact tot_congr fun l h1 h2 => ind_true (by
      rw [At0, List.take_of_length_le h1.le, h2]; omega)
  · exact tot_at0 (by omega) fun l h => ind_false h

theorem visit_zero (k N : ℕ) : tot (k+N) (k+N) (fun l => ind (At0 0 k l)) = W k * W N := by
  rw [tot_visit (by simp)]; simp [W]

/-- At a visit there is exactly one first visit. -/
theorem first_sum (h : ∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l) :
    ∑ j ∈ Icc 1 m, ind (First a j l) = 1 := by
  classical
  have hf := Nat.find_spec h
  set i := Nat.find h
  have h1 : First a i l := ⟨hf.1, hf.2.2, fun i' h2 h3 h4 =>
    Nat.find_min h h3 ⟨h2, h3.le.trans hf.2.1, h4⟩⟩
  rw [sum_eq_single_of_mem i (mem_Icc.mpr ⟨hf.1, hf.2.1⟩), ind_true h1]
  intro j hj hne
  refine ind_false fun h2 => ?_
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact h1.2.2 j h2.1 h3 h2.2.1
  · exact h2.2.2 i hf.1 h3 h1.2.1

theorem hit_eq (a : ℤ) (m : ℕ) (l : List ℕ) :
    ind (∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l) = ∑ j ∈ Icc 1 m, ind (First a j l) := by
  by_cases h : ∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l
  · rw [ind_true h, first_sum h]
  · rw [ind_false h]
    exact (sum_eq_zero fun j hj => ind_false fun h2 =>
      h ⟨j, h2.1, (mem_Icc.mp hj).2, h2.2.1⟩).symm

/-- The probability of a visit in the first m cells. -/
theorem tot_hit (hr : (r:ℤ) + a = M) (hm : m ≤ M) :
    tot M r (fun l => ind (∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l)) = ∑ j ∈ Icc 1 m, F a j * W (M-j) := by
  simp only [hit_eq]
  rw [tot_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ M := (mem_Icc.mp hj).2.trans hm
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hj'
  have h := first_markov (a := a) (j := j) (N := N) (r := r) (by push_cast at hr; exact hr) fun _ => 1
  simp only [mul_one] at h
  rw [h, W_eq, Nat.add_sub_cancel_left]

/-- The paths at 0 after k cells, by their first visit. -/
theorem tot_visit_first (hr : (r:ℤ) + a = M) (hk : 0 < k) (hm : k ≤ M) :
    tot M r (fun l => ind (At0 a k l)) = ∑ j ∈ Icc 1 k, F a j * (W (k-j) * W (M-k)) := by
  have e (l) : ind (At0 a k l) = ∑ j ∈ Icc 1 k, ind (First a j l) * ind (At0 a k l) := by
    by_cases h : At0 a k l
    · rw [← sum_mul, first_sum ⟨k, hk, le_rfl, h⟩, one_mul]
    · simp [ind_false h]
  rw [funext e, tot_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_Icc.mp hj).2
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (hj'.trans hm)
  have h := first_markov (a := a) (j := j) (N := N) (r := r) (by push_cast at hr; exact hr)
    fun l => ind (At0 0 (k-j) l)
  have h3 := visit_zero (k-j) (j+N-k)
  rw [show k-j+(j+N-k) = N by omega] at h3
  rw [h3] at h
  rw [← h]
  refine tot_congr fun l _ _ => ?_
  by_cases hf : First a j l
  · rw [ind_true hf, one_mul, one_mul]
    refine ind_congr ?_
    have h1 := hf.2.1
    have h2 : (l.take k).sum = (l.take j).sum + ((l.drop j).take (k-j)).sum := by
      rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' hj']
    unfold At0 at h1 ⊢
    rw [h2]
    constructor <;> intro h <;> omega
  · simp [ind_false hf]

/-- **The renewal equation.** -/
theorem renewal (hk : 0 < k) : W k = ∑ j ∈ Icc 1 k, F 0 j * W (k-j) := by
  have h1 := tot_visit_first (a := 0) (r := k) (M := k) (k := k) (by simp) hk le_rfl
  have h2 := visit_zero k 0
  have h0 : W 0 = 1 := by simp [W]
  simp only [add_zero, h0, mul_one, Nat.sub_self] at h1 h2
  rw [← h2, h1]

/-- **A visit is likely if the mean number of visits is not much smaller than for paths from 0.** -/
theorem hit_low (hr : (r:ℤ) + a = M) (hm : m ≤ M) {B : ℝ}
    (hB : ∀ j ∈ Icc 1 m, ∑ k ∈ Icc j m, W (k-j) * W (M-k) ≤ B * W (M-j)) :
    ∑ k ∈ Icc 1 m, tot M r (fun l => ind (At0 a k l)) ≤
      B * tot M r (fun l => ind (∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l)) := by
  rw [tot_hit hr hm, mul_sum]
  calc _ = ∑ k ∈ Icc 1 m, ∑ j ∈ Icc 1 k, F a j * (W (k-j) * W (M-k)) :=
        sum_congr rfl fun k hk => by
          have := mem_Icc.mp hk
          exact tot_visit_first hr this.1 (this.2.trans hm)
    _ = ∑ j ∈ Icc 1 m, ∑ k ∈ Icc j m, F a j * (W (k-j) * W (M-k)) :=
        sum_comm' fun k j => by simp only [mem_Icc]; omega
    _ ≤ _ := sum_le_sum fun j hj => by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (hB j hj) (F_nonneg a j)
        linarith

end OracleCount.WeakTrend
