module

public import HaarRisk.KnotPruning
public import HaarRisk.KnotBlocks
public import HaarRisk.KnotSandwich
public import HaarRisk.KnotBrownian
public import HaarRisk.KnotListGap
public import HaarRisk.KnotFreeMax
public import HaarRisk.KnotRefit
public import HaarRisk.KnotFresh
public import HaarRisk.KnotExterior
import Mathlib.Tactic

/-! # Gaussian selection on one or many trees

See oracle/notes/knot-stein.md, "Selection from a fixed tree" and
"How much width cost must remain?". The risk identity is
`Menu.refinement_identity`, the lower bounds are `SplitTree.tree_oracle`
and `SplitTree.tree_cubic`, and sharpness is `midpoint_sharpness`.

For "Choosing a tree on the same data", see `Many.brownian_many` (7).
For "Why preassigned trees miss the free optimum", see
`ListGap.comparison` and `ListGap.tree_comparison` (10).

For "A uniform gap for independent refitting" in oracle/notes/knot-noise.md,
see `Free.Refit.independent`, `Free.Refit.fresh_mean` and `Free.Refit.reuse_mean`.

Here we average the noise of the forced block boundaries and the global
constant to recover the midpoint experiment from binwise loss. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Blocks
open MeasureTheory ProbabilityTheory Finset

variable {n : ℕ}

/-- The first n−1 entries of y give the forced contrasts and the last gives
the root. The n entries of x are the optional midpoint contrasts. -/
def contrasts (y x : Fin n → ℝ) : Label → ℝ
  | .inl j => if h : j < n then y ⟨j,h⟩ else 0
  | .inr j => if h : j < n then x ⟨j,h⟩ else 0

def root (hn : 2 ≤ n) (y : Fin n → ℝ) := y ⟨n-1, by omega⟩

theorem at_midpoint (y x : Fin n → ℝ) :
    (fun j => contrasts y x (midpoint j)) = x := by
  funext j
  simp [contrasts, midpoint]

private theorem centred (i : Fin n) :
    Integrable (fun y => y i^2 - 1) (law (Fin n)) ∧
    (∫ y, y i^2 - 1 ∂law (Fin n)) = 0 := by
  have he := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  refine ⟨(coordinate_int i).sub (integrable_const _), ?_⟩
  rw [integral_sub (coordinate_int i) (integrable_const _)]
  change (∫ y, Function.eval i y ^ 2 ∂law (Fin n)) - _ = 0
  rw [← integral_map he.measurable.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop),
    he.map_eq, gaussian_square, integral_const, probReal_univ, one_smul, sub_self]

private theorem forced_mean (hn : 2 ≤ n) (x : Fin n → ℝ) (a : ℝ) :
    (∫ y, ((root hn y)^2 - 1 + ∑ i ∈ forced n, ((contrasts y x i)^2 - 1)) + a
      ∂law (Fin n)) = a := by
  have hi (i : Label) (h : i ∈ forced n) :
      Integrable (fun y => (contrasts y x i)^2 - 1) (law (Fin n)) ∧
      (∫ y, (contrasts y x i)^2 - 1 ∂law (Fin n)) = 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hj' : j < n := (mem_range.mp hj).trans_le (Nat.sub_le ..)
    simpa only [contrasts, dite_eq_left hj'] using centred (n := n) ⟨j,hj'⟩
  have hr : Integrable (fun y => (root hn y)^2 - 1) (law (Fin n)) :=
    (centred _).1
  have hf := integrable_finsetSum (forced n) fun i h => (hi i h).1
  rw [integral_add (hr.fun_add hf) (integrable_const _), integral_add hr hf,
    integral_finsetSum _ (fun i h => (hi i h).1), Finset.sum_eq_zero (fun i h => (hi i h).2),
    integral_const, probReal_univ, one_smul]
  rw [show (∫ y, (root hn y)^2 - 1 ∂law (Fin n)) = 0 from (centred _).2, zero_add, zero_add]

theorem mean_loss {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n)
    (x : Fin n → ℝ) (S : Finset (Fin n)) :
    (∫ y, (tree d n).byBin (fun w z => w^3/12 + z^2) (contrasts y x)
      (selected S) (root hn y) ∂law (Fin n)) = (midpointMenu n hn).loss (5*n) x S := by
  simp_rw [loss_byBin hd hd3 hn, at_midpoint, forced_mean]

theorem mean_noise {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) (hn : 2 ≤ n)
    (x : Fin n → ℝ) (S : Finset (Fin n)) :
    (∫ y, (tree d n).byBin (fun _ z => z^2 - 1) (contrasts y x)
      (selected S) (root hn y) ∂law (Fin n)) = ∑ i ∈ S, (x i^2 - 1) := by
  have he (y : Fin n → ℝ) :
      (tree d n).byBin (fun _ z => z^2 - 1) (contrasts y x) (selected S) (root hn y) =
      ((root hn y)^2 - 1 + ∑ i ∈ forced n, ((contrasts y x i)^2 - 1)) +
        ∑ i ∈ S, (x i^2 - 1) := by
    have h := SplitTree.byBin_decomp (valid hd hd3 (show 0 < n by omega))
      (allows hd (by omega) S) (root hn y) (contrasts y x) 0 1 (-1)
    rw [sum_selected] at h
    simpa [contrasts, midpoint, sub_eq_add_neg, add_assoc] using h
  simp_rw [he, forced_mean]

end OracleCount.Knot.Blocks
