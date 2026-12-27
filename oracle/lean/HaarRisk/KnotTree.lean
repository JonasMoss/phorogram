module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Deterministic interval-tree geometry for Gaussian split selection

See `oracle/notes/knot-stein.md`, equations (1)–(3). Leaves specify their
positive lengths, and each internal node splits the interval occupied by
its leaves into two consecutive pieces. Only its own split can be used
before proceeding into either child.
-/
open Finset
noncomputable section
@[expose] public section
namespace OracleCount.Knot

inductive SplitTree (ι : Type) where
  | leaf (w : ℝ)
  | fork (i : ι) (l r : SplitTree ι)

namespace SplitTree
variable {ι : Type}

def width : SplitTree ι → ℝ
  | .leaf w => w
  | .fork _ l r => l.width + r.width

variable [DecidableEq ι]

def labels : SplitTree ι → Finset ι
  | .leaf _ => ∅
  | .fork i l r => insert i (l.labels ∪ r.labels)

/-- Valid labels are unique, every leaf has positive length and each
signal coefficient is a Haar contrast of the line, in either orientation. -/
inductive Valid (μ : ι → ℝ) : SplitTree ι → Prop where
  | leaf {w : ℝ} (hw : 0 < w) : Valid μ (.leaf w)
  | fork {i : ι} {l r : SplitTree ι}
      (hl : Valid μ l) (hr : Valid μ r)
      (hi : i ∉ l.labels ∪ r.labels) (hd : Disjoint l.labels r.labels)
      (hm : (μ i)^2 = (l.width + r.width) * l.width * r.width / 4) :
      Valid μ (.fork i l r)

/-- A pruning is indexed by its set of retained split labels. -/
inductive Allows : SplitTree ι → Finset ι → Prop where
  | stop (T : SplitTree ι) : Allows T ∅
  | split {i : ι} {l r : SplitTree ι} {A B : Finset ι}
      (hl : Allows l A) (hr : Allows r B) :
      Allows (.fork i l r) (insert i (A ∪ B))

variable {T : SplitTree ι} {S U : Finset ι} {μ : ι → ℝ}

theorem Valid.width_pos (hv : T.Valid μ) : 0 < T.width := by
  induction hv with
  | leaf hw => exact hw
  | fork _ _ _ _ _ ih jh => exact add_pos ih jh

theorem Allows.subset (h : T.Allows S) : S ⊆ T.labels := by
  induction h with
  | stop => exact empty_subset _
  | split _ _ ih jh => exact insert_subset_insert _ (union_subset_union ih jh)

theorem Allows.union (h : T.Allows S) (k : T.Allows U) : T.Allows (S ∪ U) := by
  induction h generalizing U with
  | stop => simpa using k
  | @split i l r A B hl hr ih jh =>
    cases k with
    | stop => simpa using (Allows.split (i := i) hl hr)
    | @split _ _ _ C D hc hd =>
      have he : insert i (A ∪ B) ∪ insert i (C ∪ D) = insert i (A ∪ C ∪ (B ∪ D)) := by
        ext; simp; tauto
      rw [he]
      exact Allows.split (ih hc) (jh hd)

/-- Taking the common refinement of any family of prunings stays in the tree. -/
theorem allows_biUnion {α : Type} {A : Finset α} {f : α → Finset ι}
    (h : ∀ j ∈ A, T.Allows (f j)) : T.Allows (A.biUnion f) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Allows.stop T
  | @insert i A hi ih =>
    rw [Finset.biUnion_insert]
    exact (h i (mem_insert_self ..)).union (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem sum_split {i : ι} {l r : SplitTree ι} {A B : Finset ι}
    (hl : l.Allows A) (hr : r.Allows B) (hi : i ∉ l.labels ∪ r.labels)
    (hd : Disjoint l.labels r.labels) (f : ι → ℝ) :
    ∑ j ∈ insert i (A ∪ B), f j = f i + (∑ j ∈ A, f j) + ∑ j ∈ B, f j := by
  have hii : i ∉ A ∪ B := fun h => hi (union_subset_union hl.subset hr.subset h)
  rw [sum_insert hii, sum_union (hd.mono hl.subset hr.subset), add_assoc]

/-- The regular optimum gives a lower bound on the cost of every
deterministic pruning. The remaining single-bin term is a square. -/
theorem line_lower {d : ℝ} (hv : T.Valid μ) (hs : T.Allows S)
    (hd : 0 < d) (hd3 : d^3 = 6) :
    3/(2*d)*T.width ≤ T.width^3/12+1+∑ i ∈ S, (1-(μ i)^2) := by
  induction hs with
  | stop T =>
    rw [sum_empty, add_zero]
    have hb : 3/(2*d) = d^2/4 := by
      field_simp
      linarith
    rw [hb]
    have hw := hv.width_pos
    linarith [mul_nonneg (sq_nonneg (T.width-d)) (show 0 ≤ T.width+2*d by positivity)]
  | @split i l r A B hl hr ih jh =>
    cases hv with
    | fork vl vr hi hd' hm =>
      rw [width, sum_split hl hr hi hd', hm]
      linarith [ih vl, jh vr]

theorem bias_nonneg (hv : T.Valid μ) (hs : T.Allows S) :
    0 ≤ T.width^3/12+1 - 1 - ∑ i ∈ S, (μ i)^2 := by
  induction hs with
  | stop T =>
    have hw := hv.width_pos
    rw [sum_empty, add_sub_cancel_right, sub_zero]
    positivity
  | @split i l r A B hl hr ih jh =>
    cases hv with
    | fork vl vr hi hd hm =>
      rw [width, sum_split hl hr hi hd, hm]
      linarith [ih vl, jh vr]

end SplitTree
end OracleCount.Knot
