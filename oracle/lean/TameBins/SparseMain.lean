module

public import TameBins.SparseDetMain
public import TameBins.SparseProbMain
public import TameBins.SparseEndsMain
public import TameBins.SparseStepMain
public import TameBins.TameShape
public import TameBins.ExampleIndex

/-!
# The sparse law for the heaviest tails and poles
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace TameBins

/-- One far region: its bins follow the sparse law. -/
theorem Sparse.frame_goal : Sparse.FrameGoal := Sparse.prob_goal Sparse.det_goal

/-- **The sparse law.** Let `f` have finitely many pieces and regular ends, and let `ell f` have no
finite moment of positive order. Then all best histograms have about `√e / 2 * n * farMass f n`
bins, and the numbers of observations in them follow the sparse law. -/
theorem sparse_law : SparseLaw := Sparse.sparse_step Sparse.frame_goal Sparse.ends_goal

/-- **The sparse law for tame densities**: definable in an o-minimal structure with `exp`. -/
theorem tame_sparse_law.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : OMinimal L)
    (he : DefinableFun L Real.exp) {f : ℝ → ℝ} {D : Set ℝ} (hf : DefinableFun L f)
    (hd : Density f) (hD : IsDomain f D) (hi : index f = 1) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun n c =>
      |(c.length : ℝ) / (n * farMass f n) - √(Real.exp 1) / 2| ≤ ε ∧
      ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε :=
  sparse_law f D (tame_shape L hL f hf hd) (tame_logShape L hL he f hf hd) hD hi ε hε

end TameBins
