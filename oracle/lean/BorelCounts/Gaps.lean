module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! Consecutive differences of finite integer lists. One insertion raises the number of
differences equal to `k` by at most two and lowers it by at most one. Both are attained. -/

@[expose] public section
namespace OracleCount

/-- Number of consecutive differences equal to `k`. -/
def gapCount (k : ℤ) : List ℤ → ℕ
  | a :: b :: l => (if b - a = k then 1 else 0) + gapCount k (b :: l)
  | _ => 0

variable {k x : ℤ}

@[simp] theorem gapCount_nil : gapCount k [] = 0 := rfl

@[simp] theorem gapCount_singleton (a : ℤ) : gapCount k [a] = 0 := rfl

theorem gapCount_cons (a b : ℤ) (l : List ℤ) :
    gapCount k (a :: b :: l) = (if b - a = k then 1 else 0) + gapCount k (b :: l) := rfl

/-- Cut a list at one of its entries. -/
theorem gapCount_cut (l m : List ℤ) (a : ℤ) :
    gapCount k (l ++ a :: m) = gapCount k (l ++ [a]) + gapCount k (a :: m) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp [gapCount_cons]
    | cons d l =>
      simp only [List.cons_append, gapCount_cons] at ih ⊢
      rw [ih]; ring

/-- Joining two lists creates one new difference. -/
theorem gapCount_join (l m : List ℤ) (a b : ℤ) :
    gapCount k ((l ++ [a]) ++ b :: m) =
      gapCount k (l ++ [a]) + (if b - a = k then 1 else 0) + gapCount k (b :: m) := by
  rw [List.append_assoc, List.singleton_append, gapCount_cut, gapCount_cons, add_assoc]

theorem gapCount_append_bounds (l m : List ℤ) :
    gapCount k l + gapCount k m ≤ gapCount k (l ++ m) ∧
      gapCount k (l ++ m) ≤ gapCount k l + gapCount k m + 1 := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · simp
  cases m with
  | nil => simp
  | cons b m =>
    rw [List.concat_eq_append, gapCount_join]
    split_ifs <;> omega

/-- **One insertion.** It raises the count by at most two and lowers it by at most one. -/
theorem gapCount_insert (l m : List ℤ) (x : ℤ) :
    gapCount k (l ++ x :: m) ≤ gapCount k (l ++ m) + 2 ∧
      gapCount k (l ++ m) ≤ gapCount k (l ++ x :: m) + 1 := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · cases m with
    | nil => simp
    | cons b m =>
      simp only [List.nil_append, gapCount_cons]
      split_ifs <;> omega
  rw [List.concat_eq_append]
  cases m with
  | nil =>
    rw [gapCount_join, List.append_nil]
    simp only [gapCount_singleton]
    split_ifs <;> omega
  | cons b m =>
    rw [gapCount_join, gapCount_join, gapCount_cons]
    split_ifs <;> omega

/-- The constant two is attained by an increasing list. -/
example : gapCount 1 [0, 2] = 0 ∧ gapCount 1 [0, 1, 2] = 2 := by decide

/-- One difference can be lost. -/
example : gapCount 2 [0, 2] = 1 ∧ gapCount 2 [0, 1, 2] = 0 := by decide

/-- Splitting a list into consecutive blocks loses at most one difference per nonempty block. -/
theorem gapCount_flatten (L : List (List ℤ)) :
    (L.map (gapCount k)).sum ≤ gapCount k L.flatten ∧
      gapCount k L.flatten ≤ (L.map (gapCount k)).sum + (L.filter (· ≠ [])).length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h := gapCount_append_bounds (k := k) l L.flatten
    rcases eq_or_ne l [] with rfl | hl
    · simpa using ih
    · simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.filter_cons, hl, ne_eq,
        not_false_eq_true, decide_true, ite_true, List.length_cons]
      simp only [ne_eq] at ih
      omega

theorem gapCount_le_length (l : List ℤ) : gapCount k l ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [gapCount_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      split_ifs <;> omega

/-- Number of pairs of neighbouring elements of a finite set at distance `k`. -/
def setGaps (k : ℤ) (S : Finset ℤ) : ℕ := gapCount k (S.sort (· ≤ ·))

theorem sort_insert_split {S : Finset ℤ} (hx : x ∉ S) :
    ∃ l m, (insert x S).sort (· ≤ ·) = l ++ x :: m ∧ S.sort (· ≤ ·) = l ++ m := by
  have hm : x ∈ (insert x S).sort (· ≤ ·) := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
  obtain ⟨l, m, h⟩ := List.append_of_mem hm
  refine ⟨l, m, h, ?_⟩
  have hs := Finset.pairwise_sort (insert x S) (· ≤ ·)
  have hn := Finset.sort_nodup (insert x S) (· ≤ ·)
  rw [h] at hs hn
  have sub : (l ++ m).Sublist (l ++ x :: m) := (List.sublist_cons_self x m).append_left l
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
    (Finset.pairwise_sort _ _) (hs.sublist sub) ?_
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hn.sublist sub)]
  intro a
  have ha : a ∈ (insert x S).sort (· ≤ ·) ↔ a ∈ l ++ x :: m := by rw [h]
  have hx' : x ∉ l ++ m := by
    rw [List.nodup_middle, List.nodup_cons] at hn
    exact hn.1
  simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_cons] at ha hx' ⊢
  grind

theorem setGaps_insert {S : Finset ℤ} (hx : x ∉ S) :
    setGaps k (insert x S) ≤ setGaps k S + 2 ∧ setGaps k S ≤ setGaps k (insert x S) + 1 := by
  obtain ⟨l, m, h₁, h₂⟩ := sort_insert_split hx
  unfold setGaps
  rw [h₁, h₂]
  exact gapCount_insert l m x

/-- Deleting one element changes the count by at most two. -/
theorem setGaps_erase {S : Finset ℤ} (hx : x ∈ S) :
    setGaps k S ≤ setGaps k (S.erase x) + 2 ∧ setGaps k (S.erase x) ≤ setGaps k S + 1 := by
  have h := setGaps_insert (k := k) (Finset.notMem_erase x S)
  rwa [Finset.insert_erase hx] at h

theorem setGaps_union (S A : Finset ℤ) (h : Disjoint S A) :
    setGaps k (S ∪ A) ≤ setGaps k S + 2 * A.card ∧ setGaps k S ≤ setGaps k (S ∪ A) + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.disjoint_insert_right] at h
    have h₁ := ih h.2
    have h₂ := setGaps_insert (k := k) (x := a) (S := S ∪ A) (by simp [h.1, ha])
    rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
    omega

/-- **Comparison of two rank sets.** Each error costs at most two. -/
theorem setGaps_compare (S T : Finset ℤ) :
    setGaps k S ≤ setGaps k T + 2 * (S \ T).card + (T \ S).card := by
  have h₁ := (setGaps_union (k := k) S (T \ S) Finset.disjoint_sdiff).2
  have h₂ := (setGaps_union (k := k) T (S \ T) Finset.disjoint_sdiff).1
  rw [Finset.union_sdiff_self_eq_union] at h₁ h₂
  rw [Finset.union_comm T S] at h₂
  omega

/-- Sorting a union of two sets, one entirely to the left of the other. -/
theorem sort_union_of_lt {S T : Finset ℤ} (h : ∀ a ∈ S, ∀ b ∈ T, a < b) :
    (S ∪ T).sort (· ≤ ·) = S.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
  have hn : (S.sort (· ≤ ·) ++ T.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb => ?_⟩
    exact (h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)).ne
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
    (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb => ?_⟩
    exact (h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)).le
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hn]
    intro a
    simp [Finset.mem_sort]

theorem setGaps_empty : setGaps k ∅ = 0 := by simp [setGaps]

theorem setGaps_le_card (S : Finset ℤ) : setGaps k S ≤ S.card - 1 := by
  have := gapCount_le_length (k := k) (S.sort (· ≤ ·))
  rwa [Finset.length_sort] at this

theorem setGaps_union_of_lt {S T : Finset ℤ} (h : ∀ a ∈ S, ∀ b ∈ T, a < b) :
    setGaps k S + setGaps k T ≤ setGaps k (S ∪ T) ∧
      setGaps k (S ∪ T) ≤ setGaps k S + setGaps k T + 1 := by
  unfold setGaps
  rw [sort_union_of_lt h]
  exact gapCount_append_bounds _ _

/-- Adding a new largest element. -/
theorem setGaps_insert_max {S : Finset ℤ} {m : ℤ} (hm : m ∈ S) (hmax : ∀ a ∈ S, a ≤ m)
    (hx : m < x) : setGaps k (insert x S) = setGaps k S + if x - m = k then 1 else 0 := by
  have h₁ : insert x S = (S.erase m ∪ {m}) ∪ {x} := by
    ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    grind
  have h₂ : S = S.erase m ∪ {m} := by
    ext a; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    grind
  have h₃ : ∀ a ∈ S.erase m, ∀ b ∈ ({m} : Finset ℤ), a < b := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp hb]
    exact lt_of_le_of_ne (hmax a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
  have h₄ : ∀ a ∈ S.erase m ∪ {m}, ∀ b ∈ ({x} : Finset ℤ), a < b := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp hb]
    exact (hmax a (h₂ ▸ ha)).trans_lt hx
  rw [h₁]
  conv_rhs => rw [h₂]
  unfold setGaps
  rw [sort_union_of_lt h₄, sort_union_of_lt h₃, Finset.sort_singleton, Finset.sort_singleton]
  have := gapCount_join (k := k) ((S.erase m).sort (· ≤ ·)) [] m x
  simpa using this

/-- Cut a set into classes along a monotone label. Each nonempty class costs one. -/
theorem setGaps_classes (S : Finset ℤ) (φ : ℤ → ℕ) (hφ : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → φ a ≤ φ b)
    (Q : ℕ) :
    ∑ q ∈ Finset.range Q, setGaps k (S.filter (φ · = q)) ≤ setGaps k (S.filter (φ · < Q)) ∧
    setGaps k (S.filter (φ · < Q)) ≤ ∑ q ∈ Finset.range Q, setGaps k (S.filter (φ · = q)) +
      ((Finset.range Q).filter fun q => (S.filter (φ · = q)).Nonempty).card := by
  induction Q with
  | zero => simp [setGaps_empty]
  | succ Q ih =>
    have hU : S.filter (φ · < Q + 1) = S.filter (φ · < Q) ∪ S.filter (φ · = Q) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_union]; grind
    have hlt : ∀ a ∈ S.filter (φ · < Q), ∀ b ∈ S.filter (φ · = Q), a < b := by
      intro a ha b hb
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
      by_contra! hle
      have := hφ b hb a ha hle
      omega
    rw [hU, Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
    rcases (S.filter (φ · = Q)).eq_empty_or_nonempty with h0 | hne
    · simp only [h0, Finset.union_empty, setGaps_empty, Finset.not_nonempty_empty, ite_false]
      simpa using ih
    · have := setGaps_union_of_lt (k := k) hlt
      rw [ite_eq_left hne, Finset.card_insert_of_notMem (by simp)]
      omega

theorem setGaps_dist (S T : Finset ℤ) :
    |(setGaps k S : ℤ) - setGaps k T| ≤ 2 * (symmDiff S T).card := by
  have h₁ := setGaps_compare (k := k) S T
  have h₂ := setGaps_compare (k := k) T S
  have h₃ : (symmDiff S T).card = (S \ T).card + (T \ S).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [h₃, abs_le]
  push_cast
  constructor <;> omega

end OracleCount
