module

public import HaarRisk.KnotLayout
import Mathlib.Tactic

/-! The binwise scores and loss from the path, for (7) of
oracle/notes/knot-stein.md. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot

open Real

theorem Cut.contrast_add (c : Cut) (X Y : ℝ → ℝ) :
    c.contrast (fun t => X t + Y t) = c.contrast X + c.contrast Y := by
  unfold contrast
  ring

namespace SplitTree

private theorem invert {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    let z := (u+v)/√(a+b)
    let y := (√a*(v/√b)-√b*(u/√a))/√(a+b)
    leftValue a b z y = u/√a ∧ rightValue a b z y = v/√b := by
  dsimp only [leftValue, rightValue]
  constructor <;> field_simp <;>
    simp only [sq_sqrt ha.le, sq_sqrt hb.le, sq_sqrt (add_pos ha hb).le] <;> ring

variable {ι : Type} [DecidableEq ι]

/-- Sum a function of width and normalized path increment over the
final bins, starting the tree at a. -/
def fromPath (k : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) : SplitTree ι → Finset ι → ℝ → ℝ
  | .leaf w, _, a => k w ((Y (a+w)-Y a) / √w)
  | .fork i l r, S, a =>
    if i ∈ S then
      fromPath k Y l (S ∩ l.labels) a +
      fromPath k Y r (S ∩ r.labels) (a+l.width)
    else k (l.width+r.width) ((Y (a+(l.width+r.width))-Y a) / √(l.width+r.width))

theorem Layout.fromPath_eq {T : SplitTree ι} {c : ι → Cut} {a : ℝ}
    (h : T.Layout c a) (k : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (S : Finset ι) :
    T.fromPath k Y S a = T.byBin k (fun j => (c j).contrast Y) S
      ((Y (a+T.width)-Y a)/√T.width) := by
  induction h generalizing S with
  | leaf => rfl
  | @fork i l r a hl hr h1 h2 h3 ih jh =>
    rw [fromPath, byBin, width]
    split_ifs
    · rw [ih, jh]
      have e := invert hl.width_pos hr.width_pos (Y (a+l.width)-Y a)
        (Y (a+(l.width+r.width))-Y (a+l.width))
      dsimp only at e
      rw [show Y (a+l.width)-Y a + (Y (a+(l.width+r.width))-Y (a+l.width)) =
        Y (a+(l.width+r.width))-Y a by ring] at e
      rw [Cut.contrast, h1, h2, h3, add_sub_cancel_left, add_sub_cancel_left,
        show a+(l.width+r.width)-(a+l.width) = r.width by ring, e.1, e.2, add_assoc]
    rfl

end SplitTree
end OracleCount.Knot
