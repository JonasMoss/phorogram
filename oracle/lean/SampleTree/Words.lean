import SampleTree.Defs

/-! # Words up to a given length, and the results of shrinking and swapping -/

noncomputable section
namespace SampleTree

/-- The words with fewer than n letters. -/
def words : ℕ → Finset Node
  | 0 => ∅
  | n + 1 => insert [] ((words n).image (false :: ·) ∪ (words n).image (true :: ·))

lemma mem_words {n : ℕ} {I : Node} : I ∈ words n ↔ I.length < n := by
  induction n generalizing I with
  | zero => simp [words]
  | succ n ih => rcases I with _ | ⟨_ | _, I⟩ <;> simp [words, ih]

@[to_additive]
lemma prod_words {α : Type*} [CommMonoid α] (n : ℕ) (f : Node → α) :
    ∏ I ∈ words (n+1), f I = f [] * ((∏ I ∈ words n, f (false :: I)) * ∏ I ∈ words n, f (true :: I)) := by
  rw [words, Finset.prod_insert (by simp), Finset.prod_union, Finset.prod_image (by simp), Finset.prod_image (by simp)]
  rw [Finset.disjoint_left]; simp

/-- The coefficients in the left half. -/
def left (b : Coeff) : Coeff := fun I => b (false :: I)
/-- The coefficients in the right half. -/
def right (b : Coeff) : Coeff := fun I => b (true :: I)
/-- The coefficients with t at the top, a in the left half and c in the right half. -/
def node (t : ℝ) (a c : Coeff) : Coeff
  | [] => t
  | false :: I => a I
  | true :: I => c I

lemma node_eta (b : Coeff) : node (b []) (left b) (right b) = b := by
  funext I; rcases I with _ | ⟨_ | _, I⟩ <;> rfl

/-- b' comes from b by shrinking and swapping. -/
inductive Reach : Coeff → Coeff → Prop
  | shrink {b b' : Coeff} (h : ∀ I, |b' I| ≤ |b I|) : Reach b b'
  | swap (b : Coeff) (I : Node) : Reach b fun J => b (swapHalves I J)
  | trans {a b c : Coeff} : Reach a b → Reach b c → Reach a c

lemma Reach.mem {Θ : Set Coeff} (hΘ : Closed Θ) {b b' : Coeff} (h : Reach b b') (hb : b ∈ Θ) : b' ∈ Θ := by
  induction h with
  | shrink h => exact hΘ.shrink _ hb _ h
  | swap b I => exact hΘ.swap _ hb I
  | trans _ _ h1 h2 => exact h2 (h1 hb)

lemma Reach.node_left {a a' : Coeff} (t : ℝ) (c : Coeff) (h : Reach a a') : Reach (node t a c) (node t a' c) := by
  induction h with
  | shrink h => refine .shrink fun I => ?_; rcases I with _ | ⟨_ | _, I⟩ <;> simp [node, h]
  | swap b I =>
    convert Reach.swap (node t b c) (false :: I) using 1
    funext J; rcases J with _ | ⟨_ | _, J⟩ <;> simp [node, swapHalves]
  | trans _ _ h1 h2 => exact h1.trans h2

lemma Reach.node_right {c c' : Coeff} (t : ℝ) (a : Coeff) (h : Reach c c') : Reach (node t a c) (node t a c') := by
  induction h with
  | shrink h => refine .shrink fun I => ?_; rcases I with _ | ⟨_ | _, I⟩ <;> simp [node, h]
  | swap b I =>
    convert Reach.swap (node t a b) (true :: I) using 1
    funext J; rcases J with _ | ⟨_ | _, J⟩ <;> simp [node, swapHalves]
  | trans _ _ h1 h2 => exact h1.trans h2

lemma Reach.node {b a c : Coeff} {t : ℝ} (ht : |t| ≤ |b []|) (ha : Reach (left b) a) (hc : Reach (right b) c) :
    Reach b (node t a c) := by
  have h : Reach b (SampleTree.node t (left b) (right b)) := .shrink fun I => by
    rcases I with _ | ⟨_ | _, I⟩ <;> simp [SampleTree.node, left, right, ht]
  exact (h.trans (ha.node_left _ _)).trans (hc.node_right _ _)

lemma Reach.flip {b a c : Coeff} {t : ℝ} (h : Reach b (SampleTree.node t a c)) : Reach b (SampleTree.node t c a) := by
  convert h.trans (.swap _ []) using 1
  funext J; rcases J with _ | ⟨_ | _, J⟩ <;> simp [SampleTree.node, swapHalves]

lemma Reach.zero (b : Coeff) : Reach b 0 := .shrink fun I => by simp

end SampleTree
