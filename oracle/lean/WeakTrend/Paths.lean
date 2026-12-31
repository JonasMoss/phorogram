module

public import WeakTrend.Limit
import Mathlib.Tactic

/-! # The gaps between the zeros of one path

`gapCubes n l` is the sum of the cubes of the gaps between consecutive zeros, and
`tot_gapCubes` its total weight. `NoZero k e`: the path has no zero among k, …, e-1.
`pairs_ge`: six times the sum of e - k over the pairs k < e ≤ n without a zero among k, …, e-1 is
at least the sum of the cubed gaps minus n. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j k e : ℕ} {l : List ℕ}

theorem at0_drop (h : At0 0 i l) (j : ℕ) : At0 0 j (l.drop i) ↔ At0 0 (i+j) l := by
  unfold At0 at h ⊢
  rw [List.take_add, List.sum_append]
  constructor <;> intro h' <;> push_cast at * <;> omega

theorem Cons.not_at0 (h : Cons i j l) (h1 : i < k) (h2 : k < i+j) : ¬ At0 0 k l := by
  intro h3
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h1
  exact h.2.2.2 (t+1) (by omega) (by omega) ((at0_drop h.1 _).mpr (by rwa [← add_assoc]))

theorem Cons.right (h : Cons i j l) : At0 0 (i+j) l := (at0_drop h.1 j).mp h.2.2.1

/-- Two different gaps do not overlap. -/
theorem Cons.unique {i' j' : ℕ} (h : Cons i j l) (h' : Cons i' j' l) (h1 : i < k) (h2 : k ≤ i+j)
    (h1' : i' < k) (h2' : k ≤ i'+j') : i = i' ∧ j = j' := by
  have hi : i = i' := by
    rcases lt_trichotomy i i' with h3 | h3 | h3
    · exact absurd h'.1 (h.not_at0 h3 (by omega))
    · exact h3
    · exact absurd h.1 (h'.not_at0 h3 (by omega))
  subst hi
  refine ⟨rfl, ?_⟩
  have p := h.2.1
  have p' := h'.2.1
  rcases lt_trichotomy j j' with h3 | h3 | h3
  · exact absurd h.right (h'.not_at0 (by omega) (by omega))
  · exact h3
  · exact absurd h'.right (h.not_at0 (by omega) (by omega))

/-- The pairs (L, i) with 1 ≤ L and i + L ≤ n. -/
def spots (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 n).sigma fun L => range (n-L+1)

theorem mem_spots {p : Σ _ : ℕ, ℕ} : p ∈ spots n ↔ 1 ≤ p.1 ∧ p.2 + p.1 ≤ n := by
  simp only [spots, mem_sigma, mem_Icc, mem_range]; omega

/-- The sum of the cubed gaps. -/
def gapCubes (n : ℕ) (l : List ℕ) : ℝ := ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ)^3

theorem tot_gapCubes (n : ℕ) : tot n n (gapCubes n) = cubes n := by
  change tot n n (fun l => ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ)^3) = _
  rw [tot_sum, cubes, sum_sigma']
  refine sum_congr rfl fun p hp => ?_
  have h := mem_spots.mp hp
  simp only [mul_comm _ ((p.1:ℝ)^3)]
  rw [tot_mul, tot_cons h.1 h.2]

/-- At most one gap contains the cell k. -/
theorem span_le (n k : ℕ) (l : List ℕ) :
    ∑ p ∈ spots n, ind (Cons p.2 p.1 l ∧ p.2 < k ∧ k ≤ p.2 + p.1) ≤ 1 := by
  by_cases h : ∃ p ∈ spots n, Cons p.2 p.1 l ∧ p.2 < k ∧ k ≤ p.2 + p.1
  · obtain ⟨p, hp, h1, h2, h3⟩ := h
    rw [sum_eq_single_of_mem p hp]
    · exact ind_le_one _
    · rintro q _ hne
      refine ind_false fun ⟨h1', h2', h3'⟩ => hne ?_
      obtain ⟨e1, e2⟩ := h1.unique h1' h2 h3 h2' h3'
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at e1 e2; subst e1 e2; rfl
  · rw [sum_eq_zero fun p hp => ind_false fun h' => h ⟨p, hp, h'⟩]; exact zero_le_one

/-- The path has no zero among k, …, e-1. -/
def NoZero (k e : ℕ) (l : List ℕ) : Prop := ∀ i, k ≤ i → i < e → ¬ At0 0 i l

theorem noZero_ge (hke : k < e) (l : List ℕ) :
    ∑ p ∈ spots n, ind (Cons p.2 p.1 l ∧ p.2 < k ∧ e ≤ p.2 + p.1) ≤ ind (NoZero k e l) := by
  by_cases h : NoZero k e l
  · rw [ind_true h]
    refine le_trans (sum_le_sum fun p _ => ind_mono fun h' => ?_) (span_le n k l)
    exact ⟨h'.1, h'.2.1, hke.le.trans h'.2.2⟩
  · rw [ind_false h]
    unfold NoZero at h
    push Not at h
    obtain ⟨i, h1, h2, h3⟩ := h
    exact (sum_eq_zero fun p _ => ind_false fun h' =>
      h'.1.not_at0 (h'.2.1.trans_le h1) (h2.trans_le h'.2.2) h3).le

/-- The pairs k < e of cells. -/
def cellPairs (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 n).sigma fun e => Ico 1 e

theorem mem_cellPairs {p : Σ _ : ℕ, ℕ} : p ∈ cellPairs n ↔ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n := by
  simp only [cellPairs, mem_sigma, mem_Icc, mem_Ico]; omega

theorem sum_dist (e : ℕ) (i : ℕ) : ∑ k ∈ Ioo i (i+e+1), (((i+e+1:ℕ):ℝ) - k) = e*(e+1)/2 := by
  induction e with
  | zero =>
    rw [show Ioo i (i+0+1) = ∅ from eq_empty_of_forall_notMem fun x hx => by
      have := mem_Ioo.mp hx; omega]
    simp
  | succ e ih =>
    have h1 : Ioo i (i+(e+1)+1) = insert (i+e+1) (Ioo i (i+e+1)) := by
      ext x; simp only [mem_Ioo, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    have h2 : ∑ k ∈ Ioo i (i+e+1), (((i+(e+1)+1:ℕ):ℝ) - k) =
        ∑ k ∈ Ioo i (i+e+1), ((((i+e+1:ℕ):ℝ) - k) + 1) := sum_congr rfl fun k _ => by push_cast; ring
    rw [h2, sum_add_distrib, ih, sum_const, Nat.card_Ioo]
    simp only [nsmul_eq_mul, mul_one, show i+e+1-i-1 = e by omega]
    push_cast; ring

/-- The pairs inside one gap of length L. -/
theorem gap_pairs (i L : ℕ) : 6 * ∑ e ∈ Ioc i (i+L), ∑ k ∈ Ioo i e, ((e:ℝ) - k) = (L:ℝ)^3 - L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : Ioc i (i+(L+1)) = insert (i+L+1) (Ioc i (i+L)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [h1, sum_insert (by simp), mul_add, ih, sum_dist]
    push_cast; ring

/-- The gaps have total length at most n. -/
theorem gapSum_le (n : ℕ) (l : List ℕ) : ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ) ≤ n := by
  have e1 : ∀ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ) =
      ∑ k ∈ Icc 1 n, ind (Cons p.2 p.1 l ∧ p.2 < k ∧ k ≤ p.2 + p.1) := by
    intro p hp
    have hp' := mem_spots.mp hp
    simp only [ind_and (Cons p.2 p.1 l)]
    rw [← mul_sum]; congr 1
    have : ∀ k ∈ Icc 1 n, ind (p.2 < k ∧ k ≤ p.2 + p.1) = if k ∈ Ioc p.2 (p.2+p.1) then 1 else 0 := by
      intro k _
      by_cases h : p.2 < k ∧ k ≤ p.2 + p.1
      · rw [ind_true h, ite_eq_left (mem_Ioc.mpr h)]
      · rw [ind_false h, ite_eq_right (mt mem_Ioc.mp h)]
    rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.mpr fun x hx => by
      simp only [mem_Ioc, mem_Icc] at hx ⊢; omega]
    simp
  rw [sum_congr rfl e1, sum_comm]
  calc _ ≤ ∑ k ∈ Icc 1 n, (1:ℝ) := sum_le_sum fun k _ => span_le n k l
    _ = n := by simp

theorem pairs_ge (n : ℕ) (l : List ℕ) :
    gapCubes n l - n ≤ 6 * ∑ p ∈ cellPairs n, ((p.1:ℝ) - p.2) * ind (NoZero p.2 p.1 l) := by
  have h1 := gapSum_le n l
  have h2 : gapCubes n l - ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ) =
      6 * ∑ q ∈ cellPairs n, ((q.1:ℝ) - q.2) *
        ∑ p ∈ spots n, ind (Cons p.2 p.1 l ∧ p.2 < q.2 ∧ q.1 ≤ p.2 + p.1) := by
    simp only [mul_sum]
    rw [sum_comm, gapCubes, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_spots.mp hp
    rw [← mul_sub, ← gap_pairs p.2, sum_sigma', mul_sum, mul_sum]
    have hs : (Ioc p.2 (p.2+p.1)).sigma (fun e => Ioo p.2 e) ⊆ cellPairs n := by
      intro q hq
      simp only [mem_sigma, mem_Ioc, mem_Ioo] at hq
      rw [mem_cellPairs]; omega
    rw [← sum_subset hs fun q hq hq' => ?_]
    · refine sum_congr rfl fun q hq => ?_
      simp only [mem_sigma, mem_Ioc, mem_Ioo] at hq
      rw [ind_and, ind_true (show p.2 < q.2 ∧ q.1 ≤ p.2+p.1 from ⟨hq.2.1, hq.1.2⟩)]; ring
    · rw [ind_and, ind_false (p := p.2 < q.2 ∧ q.1 ≤ p.2+p.1)]
      · ring
      · rintro ⟨h3, h4⟩
        have := mem_cellPairs.mp hq
        exact hq' (by simp only [mem_sigma, mem_Ioc, mem_Ioo]; omega)
  have h3 : 6 * ∑ q ∈ cellPairs n, ((q.1:ℝ) - q.2) *
        ∑ p ∈ spots n, ind (Cons p.2 p.1 l ∧ p.2 < q.2 ∧ q.1 ≤ p.2 + p.1) ≤
      6 * ∑ p ∈ cellPairs n, ((p.1:ℝ) - p.2) * ind (NoZero p.2 p.1 l) := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => ?_) (by norm_num)
    have := mem_cellPairs.mp hq
    have h4 : (q.2:ℝ) < q.1 := by exact_mod_cast this.2.1
    exact mul_le_mul_of_nonneg_left (noZero_ge this.2.1 l) (by linarith)
  linarith

end OracleCount.WeakTrend
