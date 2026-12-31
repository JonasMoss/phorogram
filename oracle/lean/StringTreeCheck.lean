import StringTree.String
import StringTree.Refit
import Mathlib.Tactic

/-! Audit of the theorems that the taut string is a greedy tree and that extra cuts in its bins do
not help, with an example. Run with `lake env lean oracle/lean/StringTreeCheck.lean`.

The example is the sample 1/2, 3/4, 19/20 with a tube of radius 1/6. The string has the vertices
1/2, 3/4 and 19/20, where it touches the upper wall, and only turns up. -/

open MeasureTheory Set
open OracleCount OracleCount.GeneralPilot OracleCount.TautString OracleCount.StringTree
noncomputable section

#print axioms string_tree
#print axioms string_tree_ties
#print axioms string_tree_early
#print axioms string_tree_down
#print axioms grenander_tree
#print axioms string_no_cut
#print axioms string_no_cut_down

namespace StringTreeCheck

def X : Fin 3 → ℝ := ![1/2, 3/4, 19/20]
def B : Bins := {(0,1/2), (1/2,3/4), (3/4,19/20), (19/20,1)}
def v (e : ℝ × ℝ) : ℝ :=
  if e.1 < 1/2 then 1/3 else if e.1 < 3/4 then 4/3 else if e.1 < 19/20 then 5/3 else 10/3

theorem mem : ∀ i, X i ∈ Ioo (0:ℝ) 1 := by
  intro i; fin_cases i <;> simp [X] <;> norm_num

theorem part : FreePartition B where
  proper e he := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num
  knots _ _ := ⟨trivial, trivial⟩
  sep e he f hf := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;> norm_num
  covers x hx := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, mem_Ico]
    rcases lt_or_ge x (1/2) with h | h
    · exact .inl ⟨hx.1, h⟩
    rcases lt_or_ge x (3/4) with h1 | h1
    · exact .inr (.inl ⟨h, h1⟩)
    rcases lt_or_ge x (19/20) with h2 | h2
    · exact .inr (.inr (.inl ⟨h1, h2⟩))
    · exact .inr (.inr (.inr ⟨h2, hx.2⟩))

theorem p1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : path B v x = x/3 := by
  have := path_bin part v (e := (0,1/2)) (by simp [B]) hx
  rw [this, path_zero]; norm_num [v]; ring

theorem p2 {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) (3/4)) : path B v x = 1/6 + 4/3*(x-1/2) := by
  have := path_bin part v (e := (1/2,3/4)) (by simp [B]) hx
  rw [this]; simp only; rw [p1 (by norm_num)]; norm_num [v]

theorem p3 {x : ℝ} (hx : x ∈ Icc (3/4:ℝ) (19/20)) : path B v x = 1/2 + 5/3*(x-3/4) := by
  have := path_bin part v (e := (3/4,19/20)) (by simp [B]) hx
  rw [this]; simp only; rw [p2 (by norm_num)]; norm_num [v]

theorem p4 {x : ℝ} (hx : x ∈ Icc (19/20:ℝ) 1) : path B v x = 5/6 + 10/3*(x-19/20) := by
  have := path_bin part v (e := (19/20,1)) (by simp [B]) hx
  rw [this]; simp only; rw [p3 (by norm_num)]; norm_num [v]

theorem lo (x : ℝ) : loCdf X x =
    ((if 1/2 < x then 1 else 0) + (if 3/4 < x then 1 else 0) + (if 19/20 < x then 1 else 0))/3 := by
  rw [loCdf, Fin.sum_univ_three, Nat.cast_ofNat]; rfl

theorem up (x : ℝ) : upCdf X x =
    ((if 1/2 ≤ x then 1 else 0) + (if 3/4 ≤ x then 1 else 0) + (if 19/20 ≤ x then 1 else 0))/3 := by
  rw [upCdf, Fin.sum_univ_three, Nat.cast_ofNat]; rfl

/-- This is the taut string of the sample. -/
theorem isString : IsString X (1/6) B v where
  part := part
  last := by rw [p4 (by norm_num)]; norm_num
  low x hx := by
    rw [up]
    rcases le_total x (1/2) with h | h
    · rw [p1 ⟨hx.1.le, h⟩]; split_ifs <;> linarith [hx.1]
    rcases le_total x (3/4) with h1 | h1
    · rw [p2 ⟨h, h1⟩]; split_ifs <;> linarith [hx.1]
    rcases le_total x (19/20) with h2 | h2
    · rw [p3 ⟨h1, h2⟩]; split_ifs <;> linarith [hx.1]
    · rw [p4 ⟨h2, hx.2.le⟩]; split_ifs <;> linarith [hx.1]
  high x hx := by
    rw [lo]
    rcases le_total x (1/2) with h | h
    · rw [p1 ⟨hx.1.le, h⟩]; split_ifs <;> linarith [hx.2]
    rcases le_total x (3/4) with h1 | h1
    · rw [p2 ⟨h, h1⟩]; split_ifs <;> linarith [hx.2]
    rcases le_total x (19/20) with h2 | h2
    · rw [p3 ⟨h1, h2⟩]; split_ifs <;> linarith [hx.2]
    · rw [p4 ⟨h2, hx.2.le⟩]; split_ifs <;> linarith [hx.2]
  turn e he e' he' h := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
      norm_num at h <;> refine .inl ⟨by norm_num [v], ?_⟩ <;> simp only [lo]
    · rw [p1 (by norm_num)]; norm_num
    · rw [p2 (by norm_num)]; norm_num
    · rw [p3 (by norm_num)]; norm_num

/-- Between 1/2 and 19/20 the string only turns up. -/
theorem isUp : Up X (1/6) B v (1/2) (19/20) where
  lt := by norm_num
  nonneg := by norm_num
  le_one := by norm_num
  left := by rw [p1 (by norm_num), lo]; norm_num
  right := by rw [p3 (by norm_num), lo]; norm_num
  turn e he e' he' h _ := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
      norm_num at h <;> norm_num [v]

/-- The full tree on [1/2, 19/20] has the single cut 3/4. -/
example : ∃ cs, Tree (FirstLowest (loCdf X)) (Done (loCdf X)) (1/2) cs (19/20) ∧
    ∀ x, x ∈ cs ↔ x = 3/4 := by
  obtain ⟨⟨cs, h⟩, h2⟩ := string_tree isString mem (by norm_num) (by norm_num) isUp
  refine ⟨cs, h, fun x => (h2 cs h x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, e, he, rfl⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> first | rfl | norm_num at hx
  · rintro rfl
    exact ⟨by norm_num, (1/2,3/4), by simp [B], rfl⟩

/-- For the density 1/2 + x no set of cuts improves the bin [1/2, 3/4] of this string. -/
example {cs : List (ℝ × ℝ)} (h : Cuts X (1/2) cs (3/4)) :
    ∫ x in (1/2:ℝ)..(3/4), (tautHist X B v x - (1/2 + x))^2 ≤
      ∫ x in (1/2:ℝ)..(3/4), (cutHist (1/2, loCdf X (1/2)) cs (3/4, loCdf X (3/4)) x - (1/2 + x))^2 :=
  string_no_cut (f := fun x => 1/2 + x) isString mem (by norm_num) (by norm_num) (e₀ := (0,1/2))
    (e := (1/2,3/4)) (e₁ := (3/4,19/20)) (by simp [B]) (by simp [B]) (by simp [B]) rfl rfl
    (by norm_num [v]) (by norm_num [v]) (fun x _ y _ hxy => by simpa using hxy) h

/-- Such cuts exist. -/
example : Cuts X (1/2) [(5/8, 1/3)] (3/4) where
  sorted := by norm_num
  share := by simp only [List.mem_singleton, forall_eq, lo, up]; norm_num

end StringTreeCheck
