module
public import GridCounts.StableCrossTest
public import GridCounts.StableVisitCrossSamples
import Mathlib.Tactic

/-! # Where to cut two polygonal paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The allowed cuts have overlap, even at a common knot. An integral
count difference absorbs two sufficiently small exchange costs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W V : ℝ → ℝ} {a b c d p v z : ℝ}

/-- The widths outside the overlap are charged only at positive prices. -/
def visitInterleave (W : ℝ → ℝ) (p v a b c d : ℝ) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ 8*((b-a + (d-c))/(c-b))*max p 0 ≤ v ∧
    0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d)

/-- Shared starts and shared ends also give free cuts. For nested edges,
only the sign change matters. -/
def visitCut (W : ℝ → ℝ) (p v a b c d : ℝ) : Prop :=
  a = c ∨ b = d ∨
  visitInterleave W p v a c b d ∨ visitInterleave W p v c a d b ∨
  (∃ s > 0, nestedCross W s a c d b) ∨ (∃ s > 0, nestedCross W s c a b d)

theorem visitCut.overlap (h : visitCut W p v a b c d) (ha : a < b) (hc : c < d) :
    a < d ∧ c < b := by
  rcases h with h|h|⟨h₁,h₂,h₃,_⟩|⟨h₁,h₂,h₃,_⟩|
    ⟨s,hs,h₁,h₂,h₃,_⟩|⟨s,hs,h₁,h₂,h₃,_⟩ <;> constructor <;> linarith

/-- An integral gap absorbs a charge of at most half the price unit. -/
theorem visit_absorb_half {n m : ℕ} {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g)
    (h : v*(|(n:ℝ)-m| - g) ≤ v/2) : |(n:ℝ)-m| ≤ 2*g := by
  rcases lt_trichotomy n m with hn|rfl|hn
  · have ht : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith : (n:ℝ)-m ≤ 0)] at h ⊢
    apply le_of_mul_le_mul_left _ hv
    linarith only [h,mul_le_mul_of_nonneg_left ht hv.le]
  · simp only [sub_self,abs_zero]
    positivity
  have ht : (m:ℝ)+1 ≤ n := by exact_mod_cast hn
  rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-m)] at h ⊢
  apply le_of_mul_le_mul_left _ hv
  linarith only [h,mul_le_mul_of_nonneg_left ht hv.le]

end OracleCount.GridCone
