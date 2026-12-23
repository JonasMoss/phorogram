import Std

/-!
# Equal starts and nominal midpoint subdivisions

The arithmetic in the upper and lower bounds in `oracle/notes/greedy-many.md`.
A start with j bins has nominal generation counts j, 2j, 4j, ...
For a common upper bound B on the count, use the last generation with
at most B cells. Its cell width is in [1/B, 2/B).

No probability or greedy optimality assumption enters these results.
In particular, they do not identify the actual empirical cuts.
-/

namespace GreedyStarts

/-- Delete all factors of two. The convention at zero is only for totality. -/
def oddPart (j : Nat) : Nat := j / 2 ^ j.trailingZeros

theorem oddPart_double (j : Nat) : oddPart (2 * j) = oddPart j := by
  by_cases h : j = 0
  · simp [h]
  unfold oddPart
  rw [Nat.trailingZeros_two_mul h, Nat.pow_succ, Nat.mul_comm _ 2,
    Nat.mul_div_mul_left _ _ (by decide)]

theorem oddPart_refine (j a : Nat) : oddPart (2 ^ a * j) = oddPart j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, oddPart_double, ih]

theorem factor (j : Nat) : 2 ^ j.trailingZeros * oddPart j = j := by
  induction j using Nat.div2Induction with
  | ind j ih =>
    by_cases h : j = 0
    · simp [h, oddPart]
    by_cases he : j % 2 = 0
    · have heq : j = 2 * (j / 2) := by omega
      have hp : 0 < j := by omega
      have htz : j.trailingZeros = (j / 2).trailingZeros + 1 := by
        rw [Nat.trailingZeros_def j, ite_eq_right h, ite_eq_left he]
      have ho : oddPart j = oddPart (j / 2) := by
        exact (congrArg oddPart heq).trans (oddPart_double _)
      rw [htz, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ho, ih hp]
      exact heq.symm
    · have ht := Nat.trailingZeros_eq_zero_of_mod_eq (n := j) (by omega)
      simp [oddPart, ht]

theorem oddPart_odd {j : Nat} (hj : 0 < j) : oddPart j % 2 = 1 := by
  induction j using Nat.div2Induction with
  | ind j ih =>
    by_cases he : j % 2 = 0
    · have heq : j = 2 * (j / 2) := by omega
      rw [heq, oddPart_double]
      exact ih hj (by omega)
    · have h : j % 2 = 1 := by omega
      simp [oddPart, Nat.trailingZeros_eq_zero_of_mod_eq h, h]

/-- Cancel a common odd part, ordered by the number of factors of two. -/
theorem ordered_refinement {j k : Nat} (h : oddPart j = oddPart k)
    (hle : j.trailingZeros ≤ k.trailingZeros) :
    k = 2 ^ (k.trailingZeros - j.trailingZeros) * j := by
  calc
    k = 2 ^ k.trailingZeros * oddPart k := (factor k).symm
    _ = 2 ^ (k.trailingZeros - j.trailingZeros) *
          (2 ^ j.trailingZeros * oddPart j) := by
      rw [← Nat.mul_assoc, Nat.pow_sub_mul_pow 2 hle, h]
    _ = _ := by rw [factor]

theorem oddPart_eq_iff {j k : Nat} :
    oddPart j = oddPart k ↔ (∃ a : Nat, k = 2 ^ a * j) ∨ (∃ a : Nat, j = 2 ^ a * k) := by
  constructor
  · intro h
    rcases Nat.le_total j.trailingZeros k.trailingZeros with hle | hle
    · exact .inl ⟨_, ordered_refinement h hle⟩
    · exact .inr ⟨_, ordered_refinement h.symm hle⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (oddPart_refine _ _).symm
    · exact oddPart_refine _ _

theorem common_generation_iff {j k : Nat} :
    (∃ a b : Nat, 2 ^ a * j = 2 ^ b * k) ↔ oddPart j = oddPart k := by
  constructor
  · rintro ⟨a,b,h⟩
    simpa only [oddPart_refine] using congrArg oddPart h
  · intro h
    rcases oddPart_eq_iff.mp h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨a, 0, by simp⟩
    · exact ⟨0, a, by simp⟩

/-- Last nominal generation with at most B bins, for 1 ≤ j ≤ B. -/
def bandCount (B j : Nat) : Nat := 2 ^ (B / j).log2 * j

theorem bandCount_spec {B j : Nat} (hj : 0 < j) (h : j ≤ B) :
    bandCount B j ≤ B ∧ B < 2 * bandCount B j := by
  constructor
  · exact (Nat.le_div_iff_mul_le hj).mp
      (Nat.log2_self_le (Nat.ne_of_gt (Nat.div_pos h hj)))
  · have ht := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_log2_self (n := B / j))
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at ht
    exact ht

private theorem no_double {B j k a : Nat} (hj : B < 2 * j) (hk : k ≤ B)
    (h : k = 2 ^ a * j) : j = k := by
  cases a with
  | zero => simpa using h.symm
  | succ a =>
    have hl := Nat.mul_le_mul_right j
      (Nat.pow_le_pow_right (by decide : 2 > 0) (show 1 ≤ a+1 by omega))
    rw [Nat.pow_one, ← h] at hl
    omega

theorem unique_in_band {B j k : Nat} (hj : j ≤ B ∧ B < 2 * j)
    (hk : k ≤ B ∧ B < 2 * k) (h : oddPart j = oddPart k) : j = k := by
  rcases oddPart_eq_iff.mp h with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact no_double hj.2 hk.1 ha
  · exact (no_double hk.2 hj.1 ha).symm

theorem bandCount_eq_iff {B j k : Nat} (hj : 0 < j ∧ j ≤ B) (hk : 0 < k ∧ k ≤ B) :
    bandCount B j = bandCount B k ↔ oddPart j = oddPart k := by
  constructor
  · intro h
    exact common_generation_iff.mp ⟨_, _, h⟩
  · intro h
    apply unique_in_band (bandCount_spec hj.1 hj.2) (bandCount_spec hk.1 hk.2)
    simpa only [bandCount, oddPart_refine] using h

/-- Count distinct values in a list, using List.eraseDups. -/
private theorem same_count {f g : Nat → Nat} (xs : List Nat)
    (he : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y ↔ g x = g y) :
    (xs.map f).eraseDups.length = (xs.map g).eraseDups.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.map_cons, List.map_cons, List.eraseDups_cons, List.eraseDups_cons,
      List.length_cons, List.length_cons, List.filter_map, List.filter_map]
    have eq : xs.filter ((fun z => !(z == f x)) ∘ f) =
        xs.filter ((fun z => !(z == g x)) ∘ g) := by
      apply List.filter_congr
      intro y hy
      apply Bool.eq_iff_iff.mpr
      simp [he y (by simp [hy]) x (by simp)]
    rw [eq]
    congr 1
    apply same_count
    · intro y hy z hz
      exact he y (.tail _ (List.mem_filter.mp hy).1) z (.tail _ (List.mem_filter.mp hz).1)
termination_by xs.length
decreasing_by
  subst_vars
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The number of distinct frequencies in one common scale band is
exactly the number of distinct odd parts, including menus with repeats. -/
theorem menu_count {B : Nat} (xs : List Nat) (h : ∀ j ∈ xs, 0 < j ∧ j ≤ B) :
    (xs.map (bandCount B)).eraseDups.length = (xs.map oddPart).eraseDups.length :=
  same_count xs (fun _ hj _ hk => bandCount_eq_iff (h _ hj) (h _ hk))

example : [1,2,3,4,5,6,7,8].map (bandCount 96) = [64,64,96,64,80,96,56,64] := by decide

end GreedyStarts
