module
public import Penalised.FastPressureGrid
import Mathlib.Tactic

/-! The local supporting line of the Gaussian grid optimiser follows from feasible two-bin moves, with both heights held fixed in the comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshCut
open Real MeasureTheory Set Filter Topology PressureGrid PressureGaussian LongResponse Interlace
open scoped Classical

variable {m : ℕ} {A : Grid m} {z : Vec m} {l c r y u v : ℝ} {Y : ℝ → ℝ}

def chord (Y : ℝ → ℝ) (x y : ℝ) := (Y y - Y x)/(y-x)
def affine (Y : ℝ → ℝ) (x y b : ℝ) := 2*b*(Y y-Y x)-b^2*(y-x)-1

theorem envelope (h : l < r) (Y : ℝ → ℝ) (u : ℝ) : affine Y l r u ≤ edge Y l r := by
  rw [Interlace.center Y u h]
  unfold affine
  linarith [div_nonneg (sq_nonneg (Y r-Y l-u*(r-l))) (sub_pos.mpr h).le]

theorem exact_height (h : l < r) (Y : ℝ → ℝ) : edge Y l r = affine Y l r (chord Y l r) := by
  rw [Interlace.center Y (chord Y l r) h]
  have he : Y r - Y l - chord Y l r * (r-l) = 0 := by
    rw [chord,div_mul_cancel₀ _ (sub_pos.mpr h).ne',sub_self]
  simp [he,affine]

theorem support (hl : l < c) (hr : c < r) (hy : y ∈ Ioo l r)
    (hh : chord Y l c < chord Y c r)
    (hs : edge Y l y + edge Y y r ≤ edge Y l c + edge Y c r) :
    (chord Y l c + chord Y c r)*(y-c)/2 ≤ Y y-Y c := by
  apply cut_support hh
  rw [exact_height hl,exact_height hr] at hs
  have he := (add_le_add (envelope hy.1 Y (chord Y l c))
    (envelope hy.2 Y (chord Y c r))).trans hs
  unfold affine at he
  linarith only [he]

def pair (D : Bins) (l c r : ℝ) := insert (l,c) (insert (c,r) D)

theorem pair_gain (A : Grid m) (z : Vec m) (D : Bins) (hl : l < c)
    (h₁ : (l,c) ∉ D) (h₂ : (c,r) ∉ D) :
    PressureGrid.gain A z (pair D l c r) =
      edge (path A z) l c + edge (path A z) c r + PressureGrid.gain A z D := by
  have he : (l,c) ∉ insert (c,r) D := by simp [hl.ne,h₁]
  rw [pair,PressureGrid.gain,Finset.sum_insert he,Finset.sum_insert h₂,← add_assoc]
  rfl

structure Move (A : Grid m) (z : Vec m) (l c r y : ℝ) : Prop where
  inside : l < c ∧ c < r
  feasible : y ∈ Ioo l r
  rest : ∃ D, (l,c) ∉ D ∧ (c,r) ∉ D ∧ (l,y) ∉ D ∧ (y,r) ∉ D ∧
    select A z = pair D l c r ∧ pair D l y r ∈ A.menu

theorem Move.line (h : Move A z l c r y)
    (hh : chord (path A z) l c < chord (path A z) c r) :
    (chord (path A z) l c + chord (path A z) c r)*(y-c)/2 ≤ path A z y-path A z c := by
  obtain ⟨D,h₁,h₂,h₃,h₄,hs,hm⟩ := h.rest
  have hb := (winner A).best z _ hm
  rw [hs,pair_gain A z D h.feasible.1 h₃ h₄,pair_gain A z D h.inside.1 h₁ h₂] at hb
  exact support h.inside.1 h.inside.2 h.feasible hh (le_of_add_le_add_right hb)

end OracleCount.Penalised.Extreme.Fast.RefreshCut
