import NoLog.Rule
import NoLog.Hist.Best

/-! # The histogram of a tree as a Haar sum

The trees of `Survey.CutTree` have pairs (j,k) as nodes, the proofs in `NoLog` have words. `place` goes from words to pairs.
`hist_tree`: the histogram with the bins of a tree is its mean plus the Haar terms of the empirical law at the cuts. -/

open Set MeasureTheory
noncomputable section
namespace NoLog
open SampleTree Survey OracleCount.PrunedTree

/-- The number of a word at its level. -/
def num : Node → ℕ
  | [] => 0
  | c :: I => (if c then 2^I.length else 0) + num I

/-- The pair (j,k) for a word. -/
def place (I : Node) : ℕ × ℕ := (I.length, num I)

lemma num_lt (I : Node) : num I < 2^I.length := by
  induction I with
  | nil => simp [num]
  | cons c I ih => rw [num, List.length_cons, pow_succ]; split_ifs <;> omega

lemma start_num (I : Node) : start I = num I / 2^I.length := by
  induction I with
  | nil => simp [num, start]
  | cons c I ih =>
    have : (0:ℝ) < 2^I.length := by positivity
    rw [start, num, ih, List.length_cons, pow_succ]; push_cast
    cases c <;> simp <;> field_simp

lemma num_child (I : Node) (c : Bool) : num (I ++ [c]) = 2 * num I + if c then 1 else 0 := by
  induction I with
  | nil => cases c <;> simp [num]
  | cons d I ih =>
    rw [List.cons_append, num, num, ih, List.length_append, List.length_singleton, pow_succ]
    split_ifs <;> omega

lemma place_left (I : Node) : place (I ++ [false]) = low (place I) := by simp [place, low, num_child]
lemma place_right (I : Node) : place (I ++ [true]) = high (place I) := by simp [place, high, num_child]

lemma place_inj : Function.Injective place := by
  intro I
  induction I with
  | nil => intro J h; have := congrArg Prod.fst h; exact (List.length_eq_zero_iff.1 this.symm).symm
  | cons c I ih =>
    intro J h
    rcases J with _ | ⟨d, J⟩
    · have := congrArg Prod.fst h; simp [place] at this
    have h1 : I.length = J.length := by have := congrArg Prod.fst h; simpa [place] using this
    have h2 : num (c :: I) = num (d :: J) := congrArg Prod.snd h
    have l1 := num_lt I; have l2 := num_lt J
    rw [num, num, h1] at h2
    rw [h1] at l1
    have h3 : c = d ∧ num I = num J := by cases c <;> cases d <;> simp at h2 ⊢ <;> omega
    rw [h3.1, ih (Prod.ext h1 h3.2)]

lemma place_surj (j : ℕ) : ∀ k < 2^j, ∃ I, place I = (j, k) := by
  induction j with
  | zero => intro k hk; exact ⟨[], Prod.ext rfl (by simp at hk; simp [num, place, hk])⟩
  | succ j ih =>
    intro k hk
    obtain ⟨I, hI⟩ := ih (k/2) (by rw [pow_succ] at hk; omega)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact ⟨I ++ [false], by rw [place_left, hI, low]; simp⟩
    · refine ⟨I ++ [true], ?_⟩; rw [place_right, hI, high]; simp; omega

/-- The number of levels that can be cut. -/
def depth (n : ℕ) : ℕ := Nat.log 2 (n^2) + 1

lemma allowed_place {n : ℕ} (hn : 1 ≤ n) (I : Node) : Allowed n (place I) ↔ I ∈ words (depth n) := by
  rw [mem_words, depth, Nat.lt_succ_iff, Nat.le_log_iff_pow_le one_lt_two (by positivity)]
  exact ⟨fun h => h.2, fun h => ⟨num_lt I, h⟩⟩

variable {n : ℕ} {T : Finset (ℕ × ℕ)}

open Classical in
/-- A sum over a tree, in words. -/
lemma sum_place (hn : 1 ≤ n) (hT : IsTree n T) (F : ℕ × ℕ → ℝ) :
    ∑ i ∈ T, F i = ∑ I ∈ words (depth n), if place I ∈ T then F (place I) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := F) place_inj.injOn]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hi
    have h1 := (hT i hi).1
    obtain ⟨I, hI⟩ := place_surj i.1 i.2 h1.1
    have hI : place I = i := hI
    exact ⟨I, ⟨(allowed_place hn I).1 (hI ▸ h1), hI ▸ hi⟩, hI⟩
  · rintro ⟨I, ⟨-, h⟩, rfl⟩; exact h

lemma dyad_place (I : Node) : dyad (place I) = (start I, start I + len I) := by
  have : (0:ℝ) < 2^I.length := by positivity
  rw [dyad, start_num, len, place]; ext <;> simp; field_simp

lemma number_place (X : Sample n) (I : Node) : count X (dyad (place I)) = number X I := by rw [dyad_place, number]

lemma number_add (X : Sample n) (I : Node) : (number X (I ++ [false]) : ℝ) + number X (I ++ [true]) = number X I := by
  rw [number_eq X I, number, number, count_hits, count_hits, start_left, start_right, len_child, len_child, lo, hi]
  congr 3; ring

open Classical in
/-- **The histogram of a tree.** -/
theorem hist_tree (hn : 1 ≤ n) (hT : IsTree n T) (X : Sample n) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    hist X (treeBins T) x = number X [] / n +
      ∑ I ∈ words (depth n), (if place I ∈ T then diff X I / (n * len I) else 0) * wave I x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set g : ℕ × ℕ → ℝ := fun i => (Ico (bin i).1 (bin i).2).indicator (fun _ => count X (bin i) / (n * ((bin i).2 - (bin i).1))) x
    with hg
  have e1 : hist X (treeBins T) x = ∑ i ∈ leaves T, g i := by
    change ∑ e ∈ (leaves T).image bin, _ = _
    rw [Finset.sum_image bin_inj.injOn]
  rw [e1, hT.sum_leaves g]
  have gp : ∀ I, g (place I) = if start I ≤ x ∧ x < start I + len I then number X I / (n * len I) else 0 := fun I => by
    have h := dyad_place I
    have h2 := number_place X I
    change g (place I) = _
    rw [hg]
    change (Ico (dyad (place I)).1 (dyad (place I)).2).indicator
      (fun _ => (count X (dyad (place I)) : ℝ) / (n * ((dyad (place I)).2 - (dyad (place I)).1))) x = _
    rw [h2, h, indicator_apply]; simp only [mem_Ico, add_sub_cancel_left]
  congr 1
  · have := gp []
    rw [show place [] = (0,0) from rfl] at this
    rw [this, ite_eq_left (by simpa [start, len] using hx)]; simp [len]
  · rw [sum_place hn hT]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    swap
    · rw [zero_mul]
    rw [← place_left, ← place_right, gp, gp, gp, start_left, start_right, len_child, len_child, wave, diff, ← number_add X I]
    have hl := len_pos I
    by_cases h1 : start I ≤ x <;> by_cases h2 : x < start I + len I / 2 <;> by_cases h3 : x < start I + len I
    all_goals try (exfalso; linarith)
    · have h4 : ¬ start I + len I / 2 ≤ x := by linarith
      simp only [h1, h2, h3, h4, and_self, ite_true, false_and, ite_false]; field_simp; ring
    · have h4 : start I + len I / 2 ≤ x := by linarith
      have h5 : x < start I + len I / 2 + len I / 2 := by linarith
      simp only [h1, h2, h3, h4, h5, and_self, ite_true, and_false, ite_false]; field_simp; ring
    · have h5 : ¬ x < start I + len I / 2 + len I / 2 := by linarith
      simp only [h2, h3, h5, and_false, ite_false]; ring
    · have h4 : ¬ start I + len I / 2 ≤ x := by linarith
      simp only [h1, h4, false_and, ite_false]; ring

end NoLog
