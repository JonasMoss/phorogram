module

public import PseudoRegular.ThinSet
public import AlmostSure.Cut
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open AlmostSure

/-- Closed form of a regular subdivision. If d vanishes the entire
interval must lie in Z, by the density condition. -/
structure ThinStride (r : Bool) (Z : Set ℝ) (x y d : ℝ) : Prop where
  left : x ∈ Z
  right : y ∈ Z
  nonneg : 0 ≤ d
  bound : x + d ≤ y
  mode : r = false → x + d = y
  next : ∀ i : ℕ, x + i*d < y → x + (i+1:ℝ)*d ∈ Z ∧ x + (i+1:ℝ)*d ≤ y
  dense : ∀ t : ℝ, x < t → t < y → ∃ u ∈ Z, u ≤ t ∧ t ≤ u + d

/-- A succession of n regions with unpriced cube sum c. -/
def ThinTrace (r : Bool) (Z : Set ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, x, y, c => x = y ∧ c = 0
  | n+1, x, y, c => ∃ z d, ThinStride r Z x z d ∧
      ThinTrace r Z n z y (c - (z-x)*d^2/12)

variable {Z : Set ℝ} {x y z d c : ℝ} {r : Bool} {n : ℕ} {B : Bins}

theorem ThinStride.le (h : ThinStride r Z x y d) : x ≤ y :=
  le_trans (le_add_of_nonneg_right h.nonneg) h.bound

theorem ThinTrace.le (h : ThinTrace r Z n x y c) : x ≤ y := by
  induction n generalizing x c with
  | zero => exact (show x = y ∧ c = 0 from h).1.le
  | succ n ih =>
    obtain ⟨z,d,hs,ht⟩ := h
    exact hs.le.trans (ih ht)

theorem ThinStride.single (r : Bool) (hx : x ∈ Z) (hy : y ∈ Z) (hle : x ≤ y) :
    ThinStride r Z x y (y-x) where
  left := hx
  right := hy
  nonneg := sub_nonneg.mpr hle
  bound := by linarith
  mode := by intro; ring
  next := by
    intro i hi
    have h0 : i = 0 := by
      by_contra hn
      have h1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
    rw [h0, Nat.cast_zero,zero_add,one_mul,add_sub_cancel]
    exact ⟨hy,le_rfl⟩
  dense := fun _ h1 h2 => ⟨x,hx,h1.le,by linarith⟩

theorem ThinStride.extend (h : ThinStride true Z y z d) (hx : x ∈ Z) (hd : x+d=y) :
    ThinStride true Z x z d where
  left := hx
  right := h.right
  nonneg := h.nonneg
  bound := hd.le.trans h.le
  mode := by simp
  next := by
    rintro (_|i) hi
    · simp only [Nat.cast_zero,zero_add,one_mul,hd]
      exact ⟨h.left,h.le⟩
    · push_cast at hi ⊢
      rw [show x + ((i:ℝ)+1+1)*d = y + (i+1:ℝ)*d by rw [← hd]; ring]
      exact h.next i (by linarith)
  dense := by
    intro t hl hr
    rcases le_or_gt t y with h1|h1
    · exact ⟨x,hx,hl.le,h1.trans hd.ge⟩
    exact h.dense _ h1 hr

end OracleCount.PseudoRegular
