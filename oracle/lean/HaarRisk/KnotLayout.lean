module

public import HaarRisk.KnotTree
public import HaarRisk.KnotHaarBase
import Mathlib.Tactic

/-! # The geometry of labelled cuts

See oracle/notes/knot-stein.md, "A random common refinement".
Placing every label at its actual split ensures disjoint or nested cuts
and identifies the unit-slope signal coefficients. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.SplitTree

inductive Layout {ι : Type} (c : ι → Cut) : SplitTree ι → ℝ → Prop where
  | leaf {w a : ℝ} (hw : 0 < w) : Layout c (.leaf w) a
  | fork {i : ι} {l r : SplitTree ι} {a : ℝ}
      (hl : Layout c l a) (hr : Layout c r (a+l.width))
      (h1 : (c i).l = a) (h2 : (c i).x = a+l.width)
      (h3 : (c i).r = a+(l.width+r.width)) : Layout c (.fork i l r) a

variable {ι : Type} {T : SplitTree ι} {c : ι → Cut} {a : ℝ}

theorem Layout.width_pos (h : T.Layout c a) : 0 < T.width := by
  induction h with
  | leaf hw => exact hw
  | fork _ _ _ _ _ ih jh => exact add_pos ih jh

variable [DecidableEq ι]

theorem Layout.contains (h : T.Layout c a) {j : ι} (hj : j ∈ T.labels) :
    a ≤ (c j).l ∧ (c j).r ≤ a+T.width := by
  induction h with
  | leaf => simp [labels] at hj
  | @fork i l r a hl hr h1 h2 h3 ih jh =>
    rw [width]
    simp only [labels,Finset.mem_insert,Finset.mem_union] at hj
    rcases hj with rfl|h|h
    · exact ⟨h1.ge,h3.le⟩
    · obtain ⟨h₁,h₂⟩ := ih h
      exact ⟨h₁,by linarith [hr.width_pos]⟩
    · obtain ⟨h₁,h₂⟩ := jh h
      exact ⟨by linarith [hl.width_pos],by linarith⟩

theorem Layout.pair (h : T.Layout c a) {i j : ι} (hi : i ∈ T.labels) (hj : j ∈ T.labels)
    (hne : i ≠ j) : (c i).Compatible (c j) := by
  induction h with
  | leaf => simp [labels] at hi
  | @fork k l r a hl hr h1 h2 h3 ih jh =>
    have left {v} (hv : v ∈ l.labels) : (c k).Compatible (c v) := by
      obtain ⟨hv₁,hv₂⟩ := hl.contains hv
      exact .inr (.inr (.inl ⟨h1.le.trans hv₁,hv₂.trans h2.ge⟩))
    have right {v} (hv : v ∈ r.labels) : (c k).Compatible (c v) := by
      obtain ⟨hv₁,hv₂⟩ := hr.contains hv
      exact .inr (.inr (.inr (.inl ⟨h2.le.trans hv₁,by linarith⟩)))
    simp only [labels,Finset.mem_insert,Finset.mem_union] at hi hj
    rcases hi with rfl|hi|hi <;> rcases hj with rfl|hj|hj
    · exact (hne rfl).elim
    · exact left hj
    · exact right hj
    · exact (left hi).symm
    · exact ih hi hj
    · exact .inl ((hl.contains hi).2.trans (hr.contains hj).1)
    · exact (right hi).symm
    · exact .inr (.inl ((hl.contains hj).2.trans (hr.contains hi).1))
    · exact jh hi hj

theorem Layout.compatible (h : T.Layout c a) (cover : ∀ i, i ∈ T.labels) :
    Pairwise fun i j => (c i).Compatible (c j) :=
  fun i j hij => h.pair (cover i) (cover j) hij

private theorem line_contrast (v : Cut) {x b d : ℝ}
    (h1 : v.l = x) (h2 : v.x = x+b) (h3 : v.r = x+(b+d))
    (hb : 0 < b) (hd : 0 < d) :
    (v.contrast (fun t => t^2/2))^2 = (b+d)*b*d/4 := by
  have scaled (m w : ℝ) (hw : 0 < w) :
      ((m+w)^2/2 - m^2/2)/Real.sqrt w = Real.sqrt w * (m+w/2) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hw).ne',mul_right_comm,← sq,Real.sq_sqrt hw.le]
    ring
  rw [Cut.contrast,h1,h2,h3,show x+(b+d)-(x+b) = d by ring,
    add_sub_cancel_left,add_sub_cancel_left,← add_assoc x b d,scaled _ _ hd,scaled _ _ hb]
  rw [show Real.sqrt b * (Real.sqrt d * (x+b+d/2)) - Real.sqrt d * (Real.sqrt b * (x+b/2)) =
      (b+d) * Real.sqrt b * Real.sqrt d / 2 by ring]
  rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hd.le,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem Layout.valid (h : T.Layout c a) :
    T.Valid (fun i => (c i).contrast (fun x => x^2/2)) := by
  induction h with
  | leaf hw => exact .leaf hw
  | @fork i l r a hl hr h1 h2 h3 ih jh =>
    refine .fork ih jh ?_ ?_ (line_contrast _ h1 h2 h3 hl.width_pos hr.width_pos)
    · intro hv
      rcases Finset.mem_union.mp hv with hv|hv
      · exact (c i).hr.not_ge ((hl.contains hv).2.trans h2.ge)
      · exact (c i).hx.not_ge (h2.le.trans (hr.contains hv).1)
    · refine Finset.disjoint_left.mpr fun j hj hk => ?_
      exact ((c j).hx.trans (c j).hr).not_ge ((hl.contains hj).2.trans (hr.contains hk).1)

end OracleCount.Knot.SplitTree
