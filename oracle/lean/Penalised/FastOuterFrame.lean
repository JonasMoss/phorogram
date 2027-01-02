module
public import Penalised.FastShapeCore
import Mathlib.Tactic

/-! Keep every feasible exterior as a separate competitor. A single
bin across the gap encodes the two outer endpoints and is never
charged in the score. This avoids choosing an optimal exterior. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterFrame
open Real Set ShapeInterface ShapeReplace

variable {n : ℕ} {X : Fin n → ℝ} {D F : Bins}
  {w h α z v y d τ A B l r u t δ ρ η : ℝ}

structure Frame (w l r : ℝ) (F : Bins) : Prop where
  valid : Valid w F
  span : (l,r) ∈ F

def outside (α z v : ℝ) (X : Fin n → ℝ) (l r : ℝ) (F : Bins) :=
  (criterion α z X F - criterion α z X {(l,r)}) / v^α

def plug (F : Bins) (l r t u : ℝ) : Bins :=
  (F \ {(l,r)}) ∪ ShapeSwap.bins l r t u

theorem Frame.insert (hf : Frame w l r F) (hw : 0 < w)
    (hc : ShapeSwap.Fits w l r t u) (α z v : ℝ) (X : Fin n → ℝ) :
    Valid w (plug F l r t u) ∧
    criterion α z X (plug F l r t u) / v^α =
      outside α z v X l r F + ShapeSwap.value α z v X l r t u := by
  have hs := Finset.singleton_subset_iff.mpr hf.span
  have h₁ := (Feasible.singleton hw (show w ≤ r-l from hf.valid.2 _ hf.span)).1
  have h₂ := hc.feasible hw
  refine ⟨replace_valid hf.valid hs h₁ h₂,?_⟩
  rw [outside,← hc.rescale hw,← add_div]
  unfold plug
  congr 1
  linarith only [criterion_change hf.valid hs h₁ h₂.1 α z X]

theorem Frame.bound (hf : Frame w l r F) (hw : 0 < w) (hv : 0 < v)
    (fit : NearMax w δ (criterion α z X) D) (hc : ShapeSwap.Fits w l r t u) :
    outside α z v X l r F + ShapeSwap.value α z v X l r t u ≤
      criterion α z X D / v^α + δ / v^α := by
  obtain ⟨hp,he⟩ := hf.insert hw hc α z v X
  rw [← he,← add_div]
  exact div_le_div_of_nonneg_right (fit.bound _ hp) (rpow_pos_of_pos hv α).le

/-- The exact outside score of a selected interface is available,
including for a mark crossing the left or right edge of the tile. -/
theorem close (hd : Valid w D) (hw : 0 < w) (c : Cut D d l t u r)
    (α z v : ℝ) (X : Fin n → ℝ) :
    ∃ F, Frame w l r F ∧ criterion α z X D / v^α =
      outside α z v X l r F + ShapeSwap.value α z v X l r t u := by
  obtain ⟨hs,hf⟩ := ShapeSwap.selected hd c.1 (c.2.2.2.2.imp_right And.left) c.2.1
  have hp := (hf.feasible hw).1
  have hl := hf.left
  obtain ⟨_,htu,hur⟩ := c.ordered hd.1
  have he := Feasible.singleton hw (show w ≤ r-l by linarith)
  refine ⟨_,⟨replace_valid hd hs hp he,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩,?_⟩
  rw [outside,← hf.rescale hw,← add_div]
  congr 1
  linarith only [criterion_change hd hs hp he.1 α z X]

structure Allowed (w y h τ ρ A B : ℝ) (F : Bins) : Prop where
  frame : Frame w (y+h*A) (y+h*B) F
  left : -3*ρ ≤ A
  right : B ≤ 3*ρ
  before : A+ρ/2 ≤ 0
  after : τ+ρ/2 ≤ B

theorem Allowed.fits (hf : Allowed w y h τ ρ A B F) (hh : 0 < h)
    (hw : w ≤ h*(ρ/2)) (ht : t ∈ Icc 0 τ) :
    ShapeSwap.Fits w (y+h*A) (y+h*B) (y+h*t) (y+h*t) := by
  refine ⟨hw.trans ?_,.inl rfl,hw.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (hf.before.trans ht.1) hh.le, mul_add h A (ρ/2)]
  · have hu : t+ρ/2 ≤ B := (add_le_add_left ht.2 _).trans hf.after
    linarith only [mul_le_mul_of_nonneg_left hu hh.le,mul_add h t (ρ/2)]

theorem selected (hd : Valid w D) (hw : 0 < w) (hh : 0 < h)
    (c : Cut D d l t u r) (hg : ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η)
    (α z v : ℝ) (X : Fin n → ℝ) :
    ∃ F, Allowed w y h τ ρ ((l-y)/h) ((r-y)/h) F ∧ criterion α z X D / v^α =
      outside α z v X l r F + ShapeSwap.value α z v X l r t u := by
  obtain ⟨F,hf,he⟩ := close hd hw c α z v X
  refine ⟨F,⟨?_,hg.left,hg.right,hg.before,hg.after⟩,he⟩
  simpa only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hf

end OracleCount.Penalised.Extreme.Fast.OuterFrame
