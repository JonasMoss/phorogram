module
public import GridCounts.StableSurplus
public import GridCounts.StableMatch
public import GridCounts.StableDeleteTest
import Mathlib.Tactic

/-! # Heights at a rival's knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The open interval between adjacent bin midpoints either contains
a rival knot or lies in one rival bin. In the second case, a small
height difference well inside the bin would give a profitable split.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

/-- Knot i+1 of x lies off the polygon through the knots of y. -/
def heightOff (W : ℝ → ℝ) (h : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range (j-1)).filter fun i => ∃ n < m, y n < x (i+1) ∧ x (i+1) < y (n+1) ∧
    h < |W (x (i+1)) - splitChord W (x (i+1)) (y n) (y (n+1))|

/-- A near contact inside a bin with room to insert the knot. -/
def heightInside (W : ℝ → ℝ) (s : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range (j-1)).filter fun i => s ≤ x (i+1) - x i ∧ ∃ n < m,
    y n + s ≤ x (i+1) ∧ x (i+1) + s ≤ y (n+1) ∧
    |W (x (i+1)) - splitChord W (x (i+1)) (y n) (y (n+1))| ≤ s^2/4

variable {W : ℝ → ℝ} {S : Set ℝ} {l r s : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem height_gain {a b p : ℝ} (hs : 0 < s) (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (hp : p ∈ S)
    (hap : a+s ≤ p) (hpb : p+s ≤ b) (hh : |W p - splitChord W p a b| ≤ s^2/4) :
    (b-a)*(s^2/8) ≤ edgeExcess S l (fee W id 0) a b := by
  have h : splitSurplus W a b p ≤ -(s^2/4) := by
    have h₁ : s ≤ p-a := by linarith
    have h₂ : s ≤ b-p := by linarith
    unfold splitSurplus splitRadius
    nlinarith only [hh,mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁)]
  have hab : a < b := by linarith
  have he := splitSurplus_abs (W:=W) hf hl ha hb hab (p:=p)
    ⟨hp,by constructor <;> linarith⟩
  rw [abs_of_nonpos (h.trans (by exact neg_nonpos.mpr (by positivity)))] at he
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)]

theorem Route.unmatched_height (hx : Route S l r x j) (hy : Route S l r y m) (hs : 0 < s)
    (W : ℝ → ℝ) (d : ℝ) :
    unmatched x j y m ⊆ deleteExceptions W (2*s) d x j ∪
      heightInside W s x j y m ∪ heightOff W (s^2/4) x j y m := by
  intro i hi
  have hi' := (mem_filter.mp hi).1
  obtain ⟨n,hn,hl,hr⟩ := hx.unmatched_cover hy hi
  by_cases h : deleteTest W (2*s) d (x i) (x (i+1)) (x (i+2))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_filter.mpr ⟨hi',h⟩))
  have h₁ : 2*s < x (i+1)-x i := lt_of_not_ge fun h₁ => h (Or.inl h₁)
  have h₂ : 2*s < x (i+2)-x (i+1) := lt_of_not_ge fun h₂ => h (Or.inr (Or.inl h₂))
  rcases le_or_gt |W (x (i+1)) - splitChord W (x (i+1)) (y n) (y (n+1))| (s^2/4) with he|he
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_filter.mpr
      ⟨hi',by linarith,n,hn,by linarith,by linarith,he⟩))
  exact Finset.mem_union_right _ (mem_filter.mpr ⟨hi',n,hn,by linarith,by linarith,he⟩)

end OracleCount.GridCone
