import Greedy.StuckSample
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Histogram trees grown from a sample

The model behind oracle/entries/fitted-trees.md. A sample is a list X of points. A bin is a pair of
cuts, see `Cut` in Greedy/StuckSample.lean: a cut stores its place and how many observations lie to
its left. A tree is a binary tree of cuts.

* A `Rule` says which cuts of a bin are allowed. Floors, balance and stopping are all rules.
* `Grown A gain l T r`: the tree T is grown on the bin from l to r. Each cut has the largest gain
  among the allowed cuts, and a bin is left alone only if it has no allowed cut. If several cuts have
  the largest gain, any of them may be taken, so one sample can have many grown trees.
* `Prunes P T`: P is T with some branches stopped earlier.
* `treeLoss f l T r`: integral of (H - f)^2, where H is the histogram on the leaves of T.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck

variable {X : List ℝ}

inductive Tree (X : List ℝ) where
  | leaf : Tree X
  | node (c : Cut X) (L R : Tree X) : Tree X

/-- The cuts of a tree from left to right. -/
def Tree.cuts : Tree X → List (Cut X)
  | leaf => []
  | node c L R => L.cuts ++ c :: R.cuts

/-- The number of bins. -/
def Tree.leaves : Tree X → ℕ
  | leaf => 1
  | node _ L R => L.leaves + R.leaves

/-- Integrated squared error on the bin from l to r of the histogram with the cuts of T. -/
def treeLoss (f : ℝ → ℝ) (l : Cut X) (T : Tree X) (r : Cut X) : ℝ := loss f l T.cuts r

/-- The bin [0,1] with the whole sample in it. -/
structure Root (l r : Cut X) : Prop where
  left : l.x = 0
  right : r.x = 1
  none : l.k = 0
  all : r.k = X.length

/-! ### Rules and scores -/

/-- `A l c r` says that the bin from l to r may be cut at c. -/
abbrev Rule (X : List ℝ) := Cut X → Cut X → Cut X → Prop

/-- The cut lies strictly inside the bin. -/
def Inside (l c r : Cut X) : Prop := l.x < c.x ∧ c.x < r.x

/-- c is the midpoint of two consecutive observations. -/
def Midpoint (c : Cut X) : Prop :=
  ∃ y ∈ X, ∃ z ∈ X, y < z ∧ (∀ v ∈ X, v ≤ y ∨ z ≤ v) ∧ c.x = (y+z)/2

/-- Both parts have width at least w. -/
def WideParts (w : ℝ) (l c r : Cut X) : Prop := w ≤ c.x - l.x ∧ w ≤ r.x - c.x

/-- Midpoints, least width w and least count k. -/
def floorRule (w : ℝ) (k : ℕ) : Rule X := fun l c r =>
  Inside l c r ∧ Midpoint c ∧ WideParts w l c r ∧ l.k + k ≤ c.k ∧ c.k + k ≤ r.k

/-- All real cuts, least width w. An observation at the cut may go to either side. -/
def realRule (w : ℝ) : Rule X := fun l c r => Inside l c r ∧ WideParts w l c r

/-- Midpoints that leave at least one observation and a share η of the count on both sides. -/
def shareRule (η : ℝ) : Rule X := fun l c r =>
  Inside l c r ∧ Midpoint c ∧ l.k < c.k ∧ c.k < r.k ∧
    η * ((r.k:ℝ) - l.k) ≤ (c.k:ℝ) - l.k ∧ η * ((r.k:ℝ) - l.k) ≤ (r.k:ℝ) - c.k

/-- Only fractions of the width in S, least width w. -/
def menuRule (S : Finset ℝ) (w : ℝ) : Rule X := fun l c r =>
  Inside l c r ∧ WideParts w l c r ∧ ∃ p ∈ S, c.x = l.x + p * (r.x - l.x)

/-- Least squares: n times the integral of H^2 over one bin. -/
def lsScore (l r : Cut X) : ℝ := ((r.k:ℝ) - l.k)^2 / (X.length * (r.x - l.x))

/-- Likelihood: 2 log H summed over the observations of one bin. -/
def logScore (l r : Cut X) : ℝ := 2 * ((r.k:ℝ) - l.k) * Real.log (height l r)

/-- The sum of F over the bins of a tree. -/
def Tree.sum (F : Cut X → Cut X → ℝ) : Cut X → Tree X → Cut X → ℝ
  | l, leaf, r => F l r
  | l, node c L R, r => L.sum F l c + R.sum F c r

/-- What a cut adds to the score. -/
def scoreGain (s : Cut X → Cut X → ℝ) (l c r : Cut X) : ℝ := s l c + s c r - s l r

/-! ### Growing and pruning -/

/-- c is allowed, and no allowed cut has a larger gain. -/
def Best (A : Rule X) (gain : Cut X → Cut X → Cut X → ℝ) (l c r : Cut X) : Prop :=
  A l c r ∧ ∀ d, A l d r → gain l d r ≤ gain l c r

/-- T is grown on the bin from l to r: always a best allowed cut, until no cut is allowed. -/
inductive Grown (A : Rule X) (gain : Cut X → Cut X → Cut X → ℝ) : Cut X → Tree X → Cut X → Prop
  | leaf {l r : Cut X} (h : ∀ c, ¬ A l c r) : Grown A gain l .leaf r
  | node {l c r : Cut X} {L R : Tree X} (h : Best A gain l c r)
      (hL : Grown A gain l L c) (hR : Grown A gain c R r) : Grown A gain l (.node c L R) r

/-- `Prunes P T`: P is a pruning of T. The cuts that remain are cuts of T. -/
inductive Prunes : Tree X → Tree X → Prop
  | stop (T : Tree X) : Prunes .leaf T
  | keep (c : Cut X) {L L' R R' : Tree X} (hL : Prunes L' L) (hR : Prunes R' R) :
      Prunes (.node c L' R') (.node c L R)

/-- All cuts of T are allowed. They need not be best, and T need not be full. -/
def Legal (A : Rule X) : Cut X → Tree X → Cut X → Prop
  | _, .leaf, _ => True
  | l, .node c L R, r => A l c r ∧ Legal A l L c ∧ Legal A c R r

/-- P has the largest score minus lam per bin among the trees that satisfy Q. -/
def MaxPriced (s : Cut X → Cut X → ℝ) (lam : ℝ) (Q : Tree X → Prop) (l : Cut X) (P : Tree X)
    (r : Cut X) : Prop :=
  Q P ∧ ∀ P', Q P' → P'.sum s l r - lam * P'.leaves ≤ P.sum s l r - lam * P.leaves

open Classical in
/-- Stop T on each branch at the first bin with at most b observations. -/
def Tree.stopAt (b : ℝ) : Cut X → Tree X → Cut X → Tree X
  | _, .leaf, _ => .leaf
  | l, .node c L R, r =>
    if (r.k:ℝ) - l.k ≤ b then .leaf else .node c (L.stopAt b l c) (R.stopAt b c r)

/-! ### Basic facts -/

/-- P holds for every bin of the tree that is a leaf. -/
def Leaves (P : Cut X → Cut X → Prop) : Cut X → Tree X → Cut X → Prop
  | l, .leaf, r => P l r
  | l, .node c L R, r => Leaves P l L c ∧ Leaves P c R r

variable {A B : Rule X} {gain : Cut X → Cut X → Cut X → ℝ} {l c r : Cut X} {T P G : Tree X}
  {s : Cut X → Cut X → ℝ} {F K : Cut X → Cut X → ℝ} {S U : Cut X → Cut X → Prop}

theorem Prunes.refl (T : Tree X) : Prunes T T := by
  induction T with
  | leaf => exact .stop _
  | node c L R hL hR => exact .keep c hL hR

theorem Grown.legal (h : Grown A gain l T r) : Legal A l T r := by
  induction h with
  | leaf => trivial
  | node h _ _ hL hR => exact ⟨h.1, hL, hR⟩

theorem Grown.full (h : Grown A gain l T r) : Leaves (fun l r => ∀ c, ¬ A l c r) l T r := by
  induction h with
  | leaf h => exact h
  | node _ _ _ hL hR => exact ⟨hL, hR⟩

theorem Legal.mono (h : Legal A l T r) (hA : ∀ l c r, A l c r → B l c r) : Legal B l T r := by
  induction T generalizing l r with
  | leaf => trivial
  | node c L R hL hR => exact ⟨hA _ _ _ h.1, hL h.2.1, hR h.2.2⟩

theorem Legal.prune (h : Legal A l T r) (hP : Prunes P T) : Legal A l P r := by
  induction hP generalizing l r with
  | stop => trivial
  | keep c _ _ hL hR => exact ⟨h.1, hL h.2.1, hR h.2.2⟩

/-- A property of the root that passes to both parts of every allowed cut holds for all leaves. -/
theorem Legal.leaves (h : Legal A l T r) (hA : ∀ l c r, A l c r → S l r → S l c ∧ S c r)
    (h0 : S l r) : Leaves S l T r := by
  induction T generalizing l r with
  | leaf => exact h0
  | node c L R hL hR =>
    obtain ⟨h1, h2⟩ := hA _ _ _ h.1 h0
    exact ⟨hL h.2.1 h1, hR h.2.2 h2⟩

theorem Leaves.and (h : Leaves S l T r) (h' : Leaves U l T r) :
    Leaves (fun l r => S l r ∧ U l r) l T r := by
  induction T generalizing l r with
  | leaf => exact ⟨h, h'⟩
  | node c L R hL hR => exact ⟨hL h.1 h'.1, hR h.2 h'.2⟩

theorem Leaves.mono (h : Leaves S l T r) (hS : ∀ l r, S l r → U l r) : Leaves U l T r := by
  induction T generalizing l r with
  | leaf => exact hS _ _ h
  | node c L R hL hR => exact ⟨hL h.1, hR h.2⟩

theorem sum_le (h : Leaves (fun l r => F l r ≤ K l r) l T r) : T.sum F l r ≤ T.sum K l r := by
  induction T generalizing l r with
  | leaf => exact h
  | node c L R hL hR => exact add_le_add (hL h.1) (hR h.2)

theorem sum_add : T.sum (fun l r => F l r + K l r) l r = T.sum F l r + T.sum K l r := by
  induction T generalizing l r with
  | leaf => rfl
  | node c L R hL hR => simp only [Tree.sum, hL, hR]; ring

theorem sum_mul (a : ℝ) : T.sum (fun l r => a * F l r) l r = a * T.sum F l r := by
  induction T generalizing l r with
  | leaf => rfl
  | node c L R hL hR => simp only [Tree.sum, hL, hR]; ring

/-- Sums of differences telescope. -/
theorem sum_tele (g : Cut X → ℝ) : T.sum (fun l r => g r - g l) l r = g r - g l := by
  induction T generalizing l r with
  | leaf => rfl
  | node c L R hL hR => simp only [Tree.sum, hL, hR]; ring

/-- Growing with a stopping rule at a count is the same as growing further and then stopping. -/
theorem Grown.stopAt (h : Grown A gain l T r) (b : ℝ) :
    Prunes (T.stopAt b l r) T ∧
      Grown (fun l c r => b < (r.k:ℝ) - l.k ∧ A l c r) gain l (T.stopAt b l r) r := by
  induction h with
  | leaf h => exact ⟨.stop _, .leaf fun c hc => h c hc.2⟩
  | @node l c r L R h _ _ hL hR =>
    unfold Tree.stopAt
    split_ifs with hb
    · exact ⟨.stop _, .leaf fun c hc => hb.not_gt hc.1⟩
    · exact ⟨.keep c hL.1 hR.1, .node ⟨⟨not_le.mp hb, h.1⟩, fun d hd => h.2 d hd.2⟩ hL.2 hR.2⟩

/-! ### The loss is a sum over the leaves -/

theorem Legal.chain (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r) (hlr : l.x < r.x)
    {ds : List (Cut X)} {q : Cut X} (hq : Cuts r ds q) : Cuts l (T.cuts ++ r :: ds) q := by
  induction T generalizing l r ds with
  | leaf => exact increasing_cons.mpr ⟨hlr, hq⟩
  | node c L R hL hR =>
    simpa [Tree.cuts] using hL h.2.1 (hA _ _ _ h.1).1 (hR h.2.2 (hA _ _ _ h.1).2 hq)

/-- The cuts of a tree increase from left to right. -/
theorem Legal.increasing (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r)
    (hlr : l.x < r.x) : Cuts l T.cuts r := by
  induction T generalizing l r with
  | leaf => exact increasing_nil.mpr hlr
  | node c L R _ hR => exact h.2.1.chain hA (hA _ _ _ h.1).1 (hR h.2.2 (hA _ _ _ h.1).2)

theorem loss_append {f : ℝ → ℝ} {a c r : Cut X} {cs ds : List (Cut X)}
    (hi : Cuts a (cs ++ c :: ds) r) (h1 : IntervalIntegrable f volume a.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume a.x r.x) :
    loss f a (cs ++ c :: ds) r = loss f a cs c + loss f c ds r := by
  induction cs generalizing a with
  | nil => exact (loss_cons hi h1 h2).2 _ _ rfl
  | cons b cs ih =>
    rw [List.cons_append] at hi ⊢
    obtain ⟨hab, hbr⟩ := increasing_cons.mp hi
    have hbc : Cuts b cs c := by
      have h := hbr
      unfold Cuts Increasing at h ⊢
      have e : b :: ((cs ++ c :: ds) ++ [r]) = (b :: (cs ++ [c])) ++ (ds ++ [r]) := by simp
      rw [e] at h
      exact (List.isChain_append.mp h).1
    have hcr : c.x < r.x := (hbr.mem c (by simp)).2
    have sub {u v : ℝ} (hu : a.x ≤ u) (huv : u ≤ v) (hv : v ≤ r.x) :
        uIcc u v ⊆ uIcc a.x r.x := by
      rw [uIcc_of_le huv, uIcc_of_le (hu.trans (huv.trans hv))]
      exact Icc_subset_Icc hu hv
    have s1 := sub hab.le hbr.lt.le le_rfl
    have s2 := sub le_rfl (hab.trans hbc.lt).le hcr.le
    rw [(loss_cons hi h1 h2).2 _ _ rfl, ih hbr (h1.mono_set s1) (h2.mono_set s1),
      (loss_cons (increasing_cons.mpr ⟨hab, hbc⟩) (h1.mono_set s2) (h2.mono_set s2)).2 _ _ rfl]
    ring

/-- The loss of a tree is the sum of the losses of its bins. -/
theorem treeLoss_eq {f : ℝ → ℝ} (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r)
    (hlr : l.x < r.x) (h1 : IntervalIntegrable f volume l.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x) :
    treeLoss f l T r = T.sum (fun l r => loss f l [] r) l r := by
  induction T generalizing l r with
  | leaf => rfl
  | node c L R hL hR =>
    obtain ⟨hc, hc'⟩ := hA _ _ _ h.1
    have s1 : uIcc l.x c.x ⊆ uIcc l.x r.x := by
      rw [uIcc_of_le hc.le, uIcc_of_le hlr.le]; exact Icc_subset_Icc le_rfl hc'.le
    have s2 : uIcc c.x r.x ⊆ uIcc l.x r.x := by
      rw [uIcc_of_le hc'.le, uIcc_of_le hlr.le]; exact Icc_subset_Icc hc.le le_rfl
    have hi : Cuts l (L.cuts ++ c :: R.cuts) r := h.increasing hA hlr
    rw [treeLoss, Tree.cuts, loss_append hi h1 h2, Tree.sum,
      ← hL h.2.1 hc (h1.mono_set s1) (h2.mono_set s1),
      ← hR h.2.2 hc' (h1.mono_set s2) (h2.mono_set s2)]
    rfl

end GrownTree
