module

public import HaarRisk.KnotTree
public import HaarRisk.KnotExample
import Mathlib.Tactic

/-! # A fixed interval tree for the midpoint menu

See `oracle/notes/knot-stein.md`, "Sharpness and negative excess noise at a
fixed count". The left labels are the forced boundaries between blocks.
The right labels are their optional midpoints, indexed from zero.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Blocks
open Finset SplitTree

abbrev Label := ℕ ⊕ ℕ

def block (d : ℝ) (i : ℕ) : SplitTree Label := .fork (.inr i) (.leaf d) (.leaf d)

/-- Add the last block to the right of the preceding ones. -/
def tree (d : ℝ) : ℕ → SplitTree Label
  | 0 => .leaf 0
  | 1 => block d 0
  | k+2 => .fork (.inl k) (tree d (k+1)) (block d (k+1))

def signal : Label → ℝ
  | .inl k => Real.sqrt (12 * (k + 1 : ℝ) * (k + 2))
  | .inr _ => Real.sqrt 3

def forced (n : ℕ) : Finset Label := (range (n-1)).image Sum.inl

def midpoint {n : ℕ} (i : Fin n) : Label := .inr i.val

def selected {n : ℕ} (S : Finset (Fin n)) : Finset Label :=
  forced n ∪ S.image midpoint

variable {d : ℝ} {n : ℕ}

theorem width (d : ℝ) (n : ℕ) : (tree d n).width = 2 * n * d := by
  induction n with
  | zero => simp [tree, SplitTree.width]
  | succ n ih =>
    cases n with
    | zero => simp [tree, block, SplitTree.width]; ring
    | succ k =>
      rw [tree, SplitTree.width, ih]
      simp [block, SplitTree.width]
      ring

private theorem labels_left (d : ℝ) (n i : ℕ) :
    Sum.inl i ∈ (tree d n).labels ↔ i < n - 1 := by
  induction n with
  | zero => simp [tree, labels]
  | succ n ih =>
    cases n with
    | zero => simp [tree, block, labels]
    | succ k =>
      rw [tree, labels, mem_insert, mem_union, ih]
      simp [block, labels]
      omega

private theorem labels_right (d : ℝ) (n i : ℕ) :
    Sum.inr i ∈ (tree d n).labels ↔ i < n := by
  induction n with
  | zero => simp [tree, labels]
  | succ n ih =>
    cases n with
    | zero => simp [tree, block, labels]
    | succ k =>
      rw [tree, labels, mem_insert, mem_union, ih]
      simp [block, labels]
      omega

private theorem block_valid (hd : 0 < d) (hd3 : d^3 = 6) (i : ℕ) :
    (block d i).Valid signal := by
  apply Valid.fork (.leaf hd) (.leaf hd)
  · simp [labels]
  · simp [labels]
  · rw [signal, Real.sq_sqrt (by norm_num), SplitTree.width]
    linarith

theorem valid (hd : 0 < d) (hd3 : d^3 = 6) (hn : 0 < n) :
    (tree d n).Valid signal := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact block_valid hd hd3 0
    | succ k =>
      rw [tree]
      apply Valid.fork (ih (by omega)) (block_valid hd hd3 _)
      · simp [labels_left, block, labels]
      · simp [block, labels, labels_right]
      · rw [signal, Real.sq_sqrt (by positivity), width]
        simp [block, SplitTree.width]
        linear_combination -2 * (k + 1 : ℝ) * (k + 2) * hd3

private theorem forced_succ (k : ℕ) :
    forced (k+2) = insert (.inl k) (forced (k+1)) := by
  simp [forced, range_add_one]

private def subsetMids (n : ℕ) (U : Finset ℕ) : Finset Label :=
  ((range n) ∩ U).image Sum.inr

private theorem prefix_succ (k : ℕ) (U : Finset ℕ) :
    subsetMids (k+1) U = subsetMids k U ∪ (if k ∈ U then {Sum.inr k} else ∅) := by
  ext j
  cases j <;> by_cases hk : k ∈ U <;> simp [hk, subsetMids, range_add_one]

private theorem block_allows (hd : 0 < d) (k : ℕ) (U : Finset ℕ) :
    (block d k).AllowsFloor d (if k ∈ U then {Sum.inr k} else ∅) := by
  split
  · simpa [block] using (AllowsFloor.split (i := (Sum.inr k : Label))
      (AllowsFloor.stop (T := .leaf d) (le_refl d))
      (AllowsFloor.stop (T := .leaf d) (le_refl d)))
  · apply AllowsFloor.stop
    simp [block, SplitTree.width, hd.le]

private theorem prefix_allows (hd : 0 < d) (hn : 0 < n) (U : Finset ℕ) :
    (tree d n).AllowsFloor d (forced n ∪ subsetMids n U) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [tree, prefix_succ]
      simpa [forced, subsetMids] using block_allows hd 0 U
    | succ k =>
      rw [tree, prefix_succ, forced_succ, insert_union, ← union_assoc]
      exact AllowsFloor.split (ih (by omega)) (block_allows hd _ _)

/-- Every set of midpoint choices can be used, with all widths at least d. -/
theorem allowsFloor (hd : 0 < d) (hn : 0 < n) (S : Finset (Fin n)) :
    (tree d n).AllowsFloor d (selected S) := by
  have hs : S.image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  have h := prefix_allows hd hn (S.image Fin.val)
  rw [subsetMids, inter_eq_right.mpr hs, image_image] at h
  exact h

theorem allows (hd : 0 < d) (hn : 0 < n) (S : Finset (Fin n)) :
    (tree d n).Allows (selected S) :=
  (allowsFloor hd hn S).allows

private theorem forced_disjoint (S : Finset (Fin n)) :
    Disjoint (forced n) (S.image midpoint) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨j, _, rfl⟩ := mem_image.mp hj
  simp [forced, midpoint] at hi

private theorem midpoint_injective : Function.Injective (midpoint (n := n)) := by
  intro i j h
  exact Fin.ext (Sum.inr.inj h)

theorem card_forced (n : ℕ) : (forced n).card = n-1 := by
  rw [forced, card_image_of_injective _ Sum.inl_injective, card_range]

theorem card_selected (S : Finset (Fin n)) : (selected S).card = n-1 + S.card := by
  rw [selected, card_union_of_disjoint (forced_disjoint S), card_forced,
    card_image_of_injective _ midpoint_injective]

theorem sum_selected (S : Finset (Fin n)) (f : Label → ℝ) :
    ∑ i ∈ selected S, f i = (∑ i ∈ forced n, f i) + ∑ i ∈ S, f (midpoint i) := by
  rw [selected, sum_union (forced_disjoint S), sum_image midpoint_injective.injOn]

theorem signal_midpoint (i : Fin n) : signal (midpoint i) = Real.sqrt 3 := rfl

/-- Before choosing any midpoints, each block contributes four units of
squared bias and one unit of noise. -/
theorem forced_cost (hd3 : d^3 = 6) (hn : 0 < n) :
    (tree d n).width^3 / 12 + 1 + ∑ i ∈ forced n, (1 - (signal i)^2) = 5 * (n : ℝ) := by
  rw [width, mul_pow, hd3]
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => norm_num [forced]
    | succ k =>
      have hi : Sum.inl k ∉ forced (k + 1) := by simp [forced]
      rw [forced_succ, sum_insert hi, signal, Real.sq_sqrt (by positivity)]
      specialize ih (by omega)
      push_cast at ih ⊢
      linarith

theorem fixed (hd3 : d^3 = 6) (hn : 2 ≤ n) (S : Finset (Fin n)) :
    (tree d n).width^3 / 12 + 1 + ∑ i ∈ selected S, (1 - (signal i)^2) =
      (midpointMenu n hn).fixed (5*n) S := by
  rw [sum_selected, ← add_assoc, forced_cost hd3 (by omega)]
  rfl

theorem fixed_byBin (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n) (S : Finset (Fin n))
    (z : ℝ) (x : Label → ℝ) :
    (tree d n).byBin (fun w _ => w^3/12 + 1) x (selected S) z =
      5 * (n : ℝ) - 2 * S.card := by
  rw [fixed_loss (valid hd hd3 (by omega)) (allows hd (by omega) S), fixed hd3 hn,
    midpointMenu_fixed]

/-- The root and the boundary contrasts give the same score contribution
for every choice. The remaining score is the midpoint menu score. -/
theorem score_byBin (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n) (S : Finset (Fin n))
    (z : ℝ) (x : Label → ℝ) :
    (tree d n).byBin (fun _ y => y^2) (fun i => signal i + x i) (selected S) z =
      (z^2 + ∑ i ∈ forced n, (signal i + x i)^2) +
      (midpointMenu n hn).score (fun j => x (midpoint j)) S := by
  rw [energy (valid hd hd3 (by omega)) (allows hd (by omega) S),
    sum_selected, ← add_assoc, Menu.score]
  simp [midpointMenu, signal_midpoint]

/-- The difference from the menu loss is precisely the centred noise of
the always-fitted coordinates. -/
theorem loss_byBin (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n) (S : Finset (Fin n))
    (z : ℝ) (x : Label → ℝ) :
    (tree d n).byBin (fun w y => w^3/12 + y^2) x (selected S) z =
      ((z^2 - 1) + ∑ i ∈ forced n, ((x i)^2 - 1)) +
      (midpointMenu n hn).loss (5*n) (fun j => x (midpoint j)) S := by
  rw [line_loss (valid hd hd3 (by omega)) (allows hd (by omega) S),
    sum_selected, Menu.loss, ← forced_cost hd3 (show 0 < n by omega)]
  have he : (∑ i ∈ forced n, ((x i)^2 - (signal i)^2)) =
      (∑ i ∈ forced n, ((x i)^2 - 1)) + ∑ i ∈ forced n, (1 - (signal i)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  simp only [midpointMenu, signal_midpoint]
  ring

/-- Every competitor in the sharpness example has exactly 2n − 1 bins
and fixed cost two above the regular grid. -/
theorem member_byBin (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n) (S : Finset (Fin n))
    (hS : S ∈ (midpointMenu n hn).sets) (z : ℝ) (x : Label → ℝ) :
    (tree d n).byBin (fun _ _ => 1) x (selected S) z = 2 * (n : ℝ) - 1 ∧
    (tree d n).byBin (fun w _ => w^3/12 + 1) x (selected S) z =
      3 / (2*d) * (tree d n).width + 2 := by
  obtain ⟨hcard, hcost⟩ := midpointMenu_member n hn S hS
  have hv := valid hd hd3 (show 0 < n by omega)
  have hs := allows hd (show 0 < n by omega) S
  constructor
  · rw [bin_count hv hs, card_selected, hcard, Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [fixed_loss hv hs, fixed hd3 hn, hcost, width]
    field_simp

end OracleCount.Knot.Blocks
