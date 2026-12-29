module
public import GridCounts.StableDetourDef
public import GridCounts.StableRefineCharge
import Mathlib.Tactic

/-! # Turns below the deletion threshold in a refinement

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. At a knot outside the profitable split interval, the triangle
inequality bounds a small change of slope by the two neighbouring
surpluses. Their signs relative to the chord need not agree.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped Classical

/-- Extra knots of y with two substantial adjacent edges and an
absolute turn at least d below the zero-price deletion threshold. -/
def thinKnots (W : ℝ → ℝ) (s d : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots y m x j).filter fun i =>
    s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
    |edgeTurn W (y i) (y (i+1)) (y (i+2))|+d ≤ (y (i+2)-y i)/2

variable {W : ℝ → ℝ} {a b l p r s d : ℝ}

private theorem thin_chord (W : ℝ → ℝ) (a b : ℝ) (hl : l < p) (hr : p < r) :
    (r-l)*|W p - splitChord W p a b| ≤
      (r-p)*|W l - splitChord W l a b| + (p-l)*|W r - splitChord W r a b| +
      (p-l)*(r-p)*|edgeTurn W l p r| := by
  let z := fun v => W v - splitChord W v a b
  have he : (r-l)*z p = (r-p)*z l + (p-l)*z r - (p-l)*(r-p)*edgeTurn W l p r := by
    have := sub_pos.mpr hl
    have := sub_pos.mpr hr
    unfold z splitChord edgeTurn edgeSlope
    simp only [div_eq_mul_inv]
    field_simp
    ring
  have h := (congrArg abs he).le.trans ((abs_sub _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hl),
    abs_of_pos (sub_pos.mpr hr),abs_of_pos (sub_pos.mpr (hl.trans hr))] at h
  exact h

private theorem thin_div (hl : l < p) (hr : p < r)
    (ht : |edgeTurn W l p r|+d ≤ (r-l)/2) :
    d ≤ (splitSurplus W a b l - splitSurplus W a b p)/(p-l) +
      (splitSurplus W a b r - splitSurplus W a b p)/(r-p) := by
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have he : (r-l)*splitRadius p a b =
      (r-p)*splitRadius l a b + (p-l)*splitRadius r a b + (p-l)*(r-p)*((r-l)/2) := by
    unfold splitRadius
    ring
  rw [div_add_div _ _ h₁.ne' h₂.ne',le_div_iff₀ (mul_pos h₁ h₂)]
  unfold splitSurplus
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos h₁ h₂).le,
    thin_chord W a b hl hr,he]

private theorem thin_weight {A v : ℝ} (hs : 0 < s) (hA : s ≤ A) (hv : 0 ≤ v) :
    s^2*(v/A) ≤ A*v := by
  rw [← mul_div_assoc,div_le_iff₀ (hs.trans_le hA)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hA 2) hv).trans_eq (by ring)

theorem thin_surplus (hs : 0 < s) (hl : s ≤ p-l) (hr : s ≤ r-p)
    (h₁ : 0 ≤ splitSurplus W a b l) (hp : 0 ≤ splitSurplus W a b p)
    (h₂ : 0 ≤ splitSurplus W a b r) (ht : |edgeTurn W l p r|+d ≤ (r-l)/2) :
    s^2*d ≤ (p-l)*splitSurplus W a b l + (r-p)*splitSurplus W a b r := by
  have h₃ := hs.trans_le hl
  have h₄ := hs.trans_le hr
  have h := (thin_div (a := a) (b := b) (sub_pos.mp h₃) (sub_pos.mp h₄) ht).trans
    (add_le_add (div_le_div_of_nonneg_right (sub_le_self _ hp) h₃.le)
      (div_le_div_of_nonneg_right (sub_le_self _ hp) h₄.le))
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans ?_
  rw [mul_add]
  exact add_le_add (thin_weight hs hl h₁) (thin_weight hs hr h₂)

/-- If the coarse path is arbitrary, the middle surplus can be
negative. Charge its absolute value to both incident edges. -/
theorem thin_surplus_abs (a b : ℝ) (hs : 0 < s) (hl : s ≤ p-l) (hr : s ≤ r-p)
    (ht : |edgeTurn W l p r|+d ≤ (r-l)/2) :
    s^2*d ≤ (p-l)*(|splitSurplus W a b l|+|splitSurplus W a b p|) +
      (r-p)*(|splitSurplus W a b p|+|splitSurplus W a b r|) := by
  have h₁ := hs.trans_le hl
  have h₂ := hs.trans_le hr
  have hv (x y : ℝ) : x-y ≤ |x|+|y| := (le_abs_self _).trans (abs_sub _ _)
  have h := (thin_div (a := a) (b := b) (sub_pos.mp h₁) (sub_pos.mp h₂) ht).trans
    (add_le_add (div_le_div_of_nonneg_right (hv _ _) h₁.le)
      (div_le_div_of_nonneg_right ((hv _ _).trans_eq (add_comm _ _)) h₂.le))
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans ?_
  rw [mul_add]
  exact add_le_add (thin_weight hs hl (by positivity)) (thin_weight hs hr (by positivity))

end OracleCount.GridCone
