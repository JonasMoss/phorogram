module

public import TameBins.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.Analysis.Analytic.Basic

/-!
# Densities that are definable in an o-minimal structure: statements

`L` is a first-order language with an interpretation on the real line. Definable means definable with
real parameters. The structure is o-minimal if every definable set of real numbers is a finite union
of points and intervals. For a set of real numbers this says that its frontier is finite.
-/

open Set FirstOrder
noncomputable section
@[expose] public section
namespace TameBins

/-- An o-minimal expansion of the ordered field of real numbers. This is a hypothesis of the theorems
on definable densities. That a given structure has the property, for example the real field itself or
the real field with `exp`, is known (Tarski, Wilkie) but not proved here. -/
structure OMinimal.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] : Prop where
  lt : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 < v 1}
  add : (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2}
  mul : (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2}
  finite : ∀ S : Set ℝ, (univ : Set ℝ).Definable₁ L S → (frontier S).Finite

/-- The graph of the function is definable. -/
def DefinableFun.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (f : ℝ → ℝ) : Prop :=
  (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | f (v 0) = v 1}

/-- **Definable densities have finitely many pieces**, and at every end a limit of `t |f'| / f`. -/
def TameShape.{u, v} : Prop := ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L →
  ∀ f, DefinableFun L f → Density f → Shape f

/-- If the exponential function is definable, the limits one logarithm further out exist too. -/
def TameLogShape.{u, v} : Prop := ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L →
  DefinableFun L Real.exp → ∀ f, DefinableFun L f → Density f → LogShape f

/-- If all definable functions of one variable are analytic off finitely many points, the
hypothesis of the gap theorem holds. -/
def TameGapEnds.{u, v} : Prop := ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L →
  (∀ g, DefinableFun L g → {x | ¬AnalyticAt ℝ g x}.Finite) →
    ∀ f, DefinableFun L f → Density f → GapEnds f

end TameBins
