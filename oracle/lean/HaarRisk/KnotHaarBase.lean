module

public import HaarRisk.KnotSlice
import Mathlib.Tactic

/-! # Labelled Haar contrasts

See oracle/notes/knot-stein.md, "A random common refinement" and
"Uniformity over the trees". Compatibility concerns only nodes in
one deterministic tree. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot

structure Cut where
  l : ℝ
  x : ℝ
  r : ℝ
  hl : 0 ≤ l
  hx : l < x
  hr : x < r

namespace Cut

def contrast (c : Cut) (Y : ℝ → ℝ) : ℝ :=
  (Real.sqrt (c.x-c.l) * ((Y c.r - Y c.x)/Real.sqrt (c.r-c.x)) -
   Real.sqrt (c.r-c.x) * ((Y c.x - Y c.l)/Real.sqrt (c.x-c.l))) / Real.sqrt (c.r-c.l)

/-- Intervals have disjoint interiors or one interval is in a child of the other. -/
def Compatible (a b : Cut) : Prop :=
  a.r ≤ b.l ∨ b.r ≤ a.l ∨ (a.l ≤ b.l ∧ b.r ≤ a.x) ∨ (a.x ≤ b.l ∧ b.r ≤ a.r) ∨
  (b.l ≤ a.l ∧ a.r ≤ b.x) ∨ (b.x ≤ a.l ∧ a.r ≤ b.r)

theorem Compatible.symm {a b : Cut} (h : Compatible a b) : Compatible b a := by
  unfold Compatible at *
  tauto

end Cut
end OracleCount.Knot
