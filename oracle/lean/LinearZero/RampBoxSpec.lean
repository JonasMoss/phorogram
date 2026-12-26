module

public import LinearZero.RampAssembly

/-!
# Local feasibility of a single record

The left mark is the source when the occupied start has count zero.
Intermediate counts are given in forward order, excluding the two ends.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Run
open FreeCuts Rigid

variable {n : ℕ}

def Realizes (X : Fin n → ℝ) (a b : Knot) (cs : List ℕ) (t : Knot)
    (m : List Knot) : Prop :=
  (if t.2 = 0 then (0,0) else t) = a ∧ m.map Prod.snd = cs ∧
  (t :: (m ++ [b])).IsChain (fun p q => p.2 < q.2) ∧ Segment X (t :: (m ++ [b]))

def Valid (X : Fin n → ℝ) (a b : Knot) (cs : List ℕ) : Prop :=
  ∃ t m, Realizes X a b cs t m

end LinearZero.Cone.Graph.Run
