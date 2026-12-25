module

public import TameBins.EdgeDense
public import TameBins.EdgeDivision
public import TameBins.EdgeMove
public import TameBins.EdgeNoise
public import TameBins.EdgeRowVar
public import TameBins.EdgeRuns
public import TameBins.EdgeSlow
public import TameBins.EdgeSparseCell
public import TameBins.ArmPlainMain
public import TameBins.RestAll

/-!
# Critical ends: the parts together

`rowGoal`: every interval between two powers of 2 in the arm of a critical end is a row of cells.
With it, the comparison of best histograms with the count of the row (`EdgeError`) gives the normal
limit for all densities in `Shape`.
-/

@[expose] public section
namespace TameBins.Edge

/-- **Every interval between two powers of 2 is a row of cells.** -/
theorem rowGoal : RowGoal :=
  rowGoal_of_parts smallCell denseCell (Sparse.sparseCell lineBound) division runBound

/-- **Critical ends** from the comparison of best histograms with the count of the row. -/
theorem armCritical_of_error (h : EdgeError) : Zone.ArmCritical :=
  armCritical_of_parts armMove slowEnd tipExists rowGoal rowVar h

/-- **The normal limit** for all densities in `Shape`, from the same comparison. -/
theorem normalLimit_of_error (h : EdgeError) : NormalLimit :=
  Rest.normalLimit_of_armSmall
    (Zone.armSmall_of_parts Zone.armPlain Zone.armThin (armCritical_of_error h))

end TameBins.Edge
