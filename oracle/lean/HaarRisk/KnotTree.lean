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

/-- Inverse Haar transform from the parent and right-minus-left contrast to
the two normalised bin increments. -/
def leftValue (a b z y : ℝ) := (Real.sqrt a * z - Real.sqrt b * y) / Real.sqrt (a+b)

def rightValue (a b z y : ℝ) := (Real.sqrt b * z + Real.sqrt a * y) / Real.sqrt (a+b)

/-- On a unit-slope line, the left and right means are the parent mean
minus half the right width and plus half the left width, respectively.
This gives the positive choice of contrast in `Valid.fork`. -/
theorem haar_line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    let z := Real.sqrt (a+b) * m
    let y := Real.sqrt (a+b) * Real.sqrt a * Real.sqrt b / 2
    y ^ 2 = (a+b)*a*b/4 ∧
    leftValue a b z y = Real.sqrt a * (m - b/2) ∧
    rightValue a b z y = Real.sqrt b * (m + a/2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le,
      Real.sq_sqrt hb.le]
    norm_num
  · rw [leftValue, div_eq_iff (by positivity)]
    linear_combination
      -Real.sqrt (a+b) * Real.sqrt a / 2 * Real.sq_sqrt hb.le
  · rw [rightValue, div_eq_iff (by positivity)]
    linear_combination
      Real.sqrt (a+b) * Real.sqrt b / 2 * Real.sq_sqrt ha.le

theorem haar_energy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z y : ℝ) :
    (leftValue a b z y)^2 + (rightValue a b z y)^2 = z^2 + y^2 := by
  rw [leftValue, rightValue, div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
  apply (div_eq_iff (by positivity)).mpr
  calc
    _ = (Real.sqrt a ^ 2 + Real.sqrt b ^ 2) * (z ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_comm]

/-- Apply the cost to each bin's width and normalised increment, then sum.
The root increment is z and the vector of split contrasts is x. -/
def byBin (k : ℝ → ℝ → ℝ) (x : ι → ℝ) : SplitTree ι → Finset ι → ℝ → ℝ
  | .leaf w, _, z => k w z
  | .fork i l r, S, z =>
    if i ∈ S then
      byBin k x l (S ∩ l.labels) (leftValue l.width r.width z (x i)) +
      byBin k x r (S ∩ r.labels) (rightValue l.width r.width z (x i))
    else k (l.width + r.width) z

private theorem mask_left {i : ι} {A B L R : Finset ι}
    (hl : A ⊆ L) (hr : B ⊆ R) (hi : i ∉ L ∪ R) (hd : Disjoint L R) :
    insert i (A ∪ B) ∩ L = A := by
  ext j
  simp only [mem_inter, mem_insert, mem_union]
  constructor
  · rintro ⟨rfl | h | h, hL⟩
    · exact (hi (mem_union_left _ hL)).elim
    · exact h
    · exact (disjoint_left.mp hd hL (hr h)).elim
  · exact fun h => ⟨Or.inr (Or.inl h), hl h⟩

/-- Binwise bias, fitted energy and bin count can all be read off the
retained contrasts. Coefficients α, β and γ weight these three terms. -/
theorem byBin_decomp (hv : T.Valid μ) (hs : T.Allows S)
    (z : ℝ) (x : ι → ℝ) (α β γ : ℝ) :
    T.byBin (fun w y => α * (w^3/12) + β*y^2 + γ) x S z =
      α * (T.width^3/12) + β*z^2 + γ + ∑ i ∈ S, (β*(x i)^2 - α*(μ i)^2 + γ) := by
  induction hs generalizing z with
  | stop T => cases T <;> simp [byBin, width]
  | @split i l r A B hl hr ih jh =>
    cases hv with
    | fork vl vr hi hd hm =>
      have hmR : insert i (A ∪ B) ∩ r.labels = B := by
        rw [union_comm]
        exact mask_left hr.subset hl.subset (by rwa [union_comm]) hd.symm
      rw [byBin, ite_eq_left (mem_insert_self ..), mask_left hl.subset hr.subset hi hd, hmR,
        ih vl, jh vr, width, sum_split hl hr hi hd, hm]
      linear_combination β * (haar_energy vl.width_pos vr.width_pos z (x i))

theorem energy (hv : T.Valid μ) (hs : T.Allows S) (z : ℝ) (x : ι → ℝ) :
    T.byBin (fun _ y => y^2) x S z = z^2 + ∑ i ∈ S, (x i)^2 := by
  simpa using byBin_decomp hv hs z x 0 1 0

theorem line_loss (hv : T.Valid μ) (hs : T.Allows S) (z : ℝ) (x : ι → ℝ) :
    T.byBin (fun w y => w^3/12 + y^2) x S z =
      T.width^3/12 + z^2 + ∑ i ∈ S, ((x i)^2 - (μ i)^2) := by
  simpa using byBin_decomp hv hs z x 1 1 0

theorem fixed_loss (hv : T.Valid μ) (hs : T.Allows S) (z : ℝ) (x : ι → ℝ) :
    T.byBin (fun w _ => w^3/12 + 1) x S z =
      T.width^3/12 + 1 + ∑ i ∈ S, (1 - (μ i)^2) := by
  simpa [sub_eq_add_neg, add_comm] using byBin_decomp hv hs z x 1 0 1

/-- The root energy is independent of the pruning, so the contrast score
has exactly the same maximisers as the penalised sum of bin energies. -/
theorem score (hv : T.Valid μ) (hs : T.Allows S)
    (z : ℝ) (x : ι → ℝ) (p : Finset ι → ℝ) :
    T.byBin (fun _ y => y^2) (fun i => μ i + x i) S z - p S =
      z^2 + ((∑ i ∈ S, (μ i + x i)^2) - p S) := by
  rw [energy hv hs, add_sub_assoc]

/-- Width cost at the actual cuts, written as a sum of nonnegative terms. -/
def widthCost (T : SplitTree ι) (d : ℝ) (S : Finset ι) : ℝ :=
  T.byBin (fun w _ => (w-d)^2*(w+2*d)/12) (fun _ => 0) S 0

theorem widthCost_eq {d : ℝ} (hv : T.Valid μ) (hs : T.Allows S)
    (hd : 0 < d) (hd3 : d^3 = 6) :
    T.widthCost d S = T.width^3/12 + 1 + ∑ i ∈ S, (1-(μ i)^2) - 3/(2*d)*T.width := by
  have hb : 3/(2*d) = d^2/4 := by field_simp; linarith
  unfold widthCost
  induction hs with
  | stop T =>
    cases T <;> simp [byBin, width, hb] <;> linarith
  | @split i l r A B hl hr ih jh =>
    cases hv with
    | fork vl vr hi hd' hm =>
      have hmR : insert i (A ∪ B) ∩ r.labels = B := by
        rw [union_comm]
        exact mask_left hr.subset hl.subset (by rwa [union_comm]) hd'.symm
      rw [byBin, ite_eq_left (mem_insert_self ..), mask_left hl.subset hr.subset hi hd', hmR]
      simp only [leftValue, rightValue, mul_zero, sub_zero, add_zero, zero_div]
      rw [ih vl, jh vr, width, sum_split hl hr hi hd', hm]
      ring

theorem bin_count (hv : T.Valid μ) (hs : T.Allows S) (z : ℝ) (x : ι → ℝ) :
    T.byBin (fun _ _ => 1) x S z = 1 + S.card := by
  simpa using byBin_decomp hv hs z x 0 0 1

/-! ## Minimum widths

In a common refinement each final bin is a bin from one of the prunings.
This preserves a minimum width, even if the unpruned tree violates it.
-/

inductive AllowsFloor (δ : ℝ) : SplitTree ι → Finset ι → Prop where
  | stop {T : SplitTree ι} (hw : δ ≤ T.width) : AllowsFloor δ T ∅
  | split {i : ι} {l r : SplitTree ι} {A B : Finset ι}
      (hl : AllowsFloor δ l A) (hr : AllowsFloor δ r B) :
      AllowsFloor δ (.fork i l r) (insert i (A ∪ B))

variable {δ : ℝ}

theorem AllowsFloor.allows (h : T.AllowsFloor δ S) : T.Allows S := by
  induction h with
  | stop => exact Allows.stop _
  | split _ _ ih jh => exact Allows.split ih jh

theorem AllowsFloor.union (h : T.AllowsFloor δ S) (k : T.AllowsFloor δ U) :
    T.AllowsFloor δ (S ∪ U) := by
  induction h generalizing U with
  | stop => simpa using k
  | @split i l r A B hl hr ih jh =>
    cases k with
    | stop => simpa using (AllowsFloor.split (i := i) hl hr)
    | @split _ _ _ C D hc hd =>
      have he : insert i (A ∪ B) ∪ insert i (C ∪ D) = insert i (A ∪ C ∪ (B ∪ D)) := by
        ext; simp; tauto
      rw [he]
      exact AllowsFloor.split (ih hc) (jh hd)

theorem allowsFloor_biUnion {α : Type} {A : Finset α} {f : α → Finset ι}
    (hne : A.Nonempty) (h : ∀ j ∈ A, T.AllowsFloor δ (f j)) :
    T.AllowsFloor δ (A.biUnion f) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hne
  | @insert i A hi ih =>
    rw [Finset.biUnion_insert]
    have hi' := h i (mem_insert_self ..)
    by_cases ha : A.Nonempty
    · exact hi'.union (ih ha fun j hj => h j (mem_insert_of_mem hj))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp ha] using hi'

end SplitTree
end OracleCount.Knot
