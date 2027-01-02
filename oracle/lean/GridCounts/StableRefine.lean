module
public import GridCounts.StableParabola
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Competitor segments refining zero-price optimal edges

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Localize the excess cost on the disjoint segments of a competitor
which contain both endpoints of an optimal edge.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

/-- Edges of y refining an edge [a,b] with both endpoints retained. -/
def refineInterval (a b : ℝ) (y : ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => UsesSite y m a ∧ UsesSite y m b ∧ a ≤ y i ∧ y i < b

/-- New knots of the competitor on refined edges, restricted to
a lower bound on the following width and two bounds on the radius. -/
def refinedSites (s D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => s ≤ y (i+1) - y i ∧ ∃ t < j,
    UsesSite y m (x t) ∧ UsesSite y m (x (t+1)) ∧ x t < y i ∧ y i < x (t+1) ∧
    s^2/2 ≤ splitRadius (y i) (x t) (x (t+1)) ∧ splitRadius (y i) (x t) (x (t+1)) ≤ D

variable {S : Set ℝ} {l r s D : ℝ} {x y : ℕ → ℝ} {j m i t : ℕ}

theorem mem_refinedSites : i ∈ refinedSites s D x j y m ↔
    i < m ∧ s ≤ y (i+1) - y i ∧ ∃ t < j,
      UsesSite y m (x t) ∧ UsesSite y m (x (t+1)) ∧ x t < y i ∧ y i < x (t+1) ∧
      s^2/2 ≤ splitRadius (y i) (x t) (x (t+1)) ∧ splitRadius (y i) (x t) (x (t+1)) ≤ D := by
  simp only [refinedSites,mem_filter,Finset.mem_range]

theorem Route.refineInterval_eq (hy : Route S l r y m) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    refineInterval (y a) (y b) y m = Finset.Ico a b := by
  ext i
  simp only [refineInterval,mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨hi,_,_,hl,hr⟩
    exact ⟨le_of_not_gt (fun h => hl.not_gt (hy.mono hi.le ha h)),
      lt_of_not_ge (fun h => hr.not_ge (hy.mono.monotoneOn hb hi.le h))⟩
  · rintro ⟨hai,hib⟩
    have hi := hib.trans_le hb
    exact ⟨hi,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hy.mono.monotoneOn ha hi.le hai,hy.mono hi.le hb hib⟩

theorem Route.refine_unique (hx : Route S l r x j) {p : ℝ} {a b : ℕ}
    (ha : a < j) (hb : b < j) (hal : x a ≤ p) (har : p < x (a+1))
    (hbl : x b ≤ p) (hbr : p < x (b+1)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((hbl.trans_lt har).not_ge (hx.mono.monotoneOn (show a+1 ≤ j from ha) hb.le h)).elim
  · exact h
  · exact ((hal.trans_lt hbr).not_ge (hx.mono.monotoneOn (show b+1 ≤ j from hb) ha.le h)).elim

theorem Route.refine_disjoint (hx : Route S l r x j) (y : ℕ → ℝ) (m : ℕ) :
    (↑(range j) : Set ℕ).PairwiseDisjoint (fun t => refineInterval (x t) (x (t+1)) y m) := by
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨_,_,_,hal,har⟩ := mem_filter.mp hi
  obtain ⟨_,_,_,hbl,hbr⟩ := mem_filter.mp hi'
  exact hne (hx.refine_unique (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hal har hbl hbr)

theorem refine_excess (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    {W : ℝ → ℝ} (hb : BestPath S (fee W id 0) x j) (ht : t < j)
    {a b : ℕ} (hab : a ≤ b) (hl : y a = x t) (hr : y b = x (t+1)) :
    (∑ i ∈ Finset.Ico a b, edgeExcess S l (fee W id 0) (y i) (y (i+1))) =
      pathCost (fee W id 0) y a b - fee W id 0 (x t) (x (t+1)) := by
  have hz := hx.edgeExcess_zero hs hb ht
  simp_rw [edgeExcess,show ∀ v w z : ℝ, v+w-z = w-(z-v) by intros; ring]
  rw [Finset.sum_sub_distrib,Finset.sum_Ico_sub (fun i => segmentValue S l (y i) (fee W id 0))
    hab,hr,hl]
  unfold edgeExcess at hz
  have h : segmentValue S l (x (t+1)) (fee W id 0) - segmentValue S l (x t) (fee W id 0) =
      fee W id 0 (x t) (x (t+1)) := by linarith
  rw [h]
  rfl

end OracleCount.GridCone
