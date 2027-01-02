module
public import GridCounts.StableHeightCount
import Mathlib.Tactic

/-! # Low interior contacts in long rival bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A large width makes the split surplus negative even for a large fixed height allowance. Pack the incoming widths to charge all contacts in the same bin to one excess.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bandWide (W : ℝ → ℝ) (A s D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range (j-1)).filter fun i => s ≤ x (i+1)-x i ∧ ∃ a < m, s ≤ x (i+1)-y a ∧
    s ≤ y (a+1)-x (i+1) ∧ D ≤ y (a+1)-y a ∧
    |W (x (i+1))-splitChord W (x (i+1)) (y a) (y (a+1))| ≤ A

theorem turnNear.bandWide_le {W : ℝ → ℝ} {S : Set ℝ} {l r s D A γ : ℝ}
    {x y : ℕ → ℝ} {j m : ℕ} (hy : turnNear S l r γ W y m) (hx : Route S l r x j)
    (hf : (S ∩ Icc l r).Finite) (hs : 0 < s) (hD : 4*A+s^2 ≤ D*s) :
    ((bandWide W A s D x j y m).card:ℝ)*s*(s^2/8) ≤ γ := by
  have hl : l ∈ S := hy.1.left ▸ hy.1.mem 0 (Nat.zero_le _)
  refine (hx.height_charge hy.1 _ (fun n => edgeExcess S l (fee W id 0) (y n) (y (n+1)))
    (by positivity) ?_ ?_).trans ?_
  · intro n hn
    exact edgeExcess_nonneg hf hl (hy.1.site hn.le) (hy.1.site hn) (hy.1.inc n hn) _
  · intro i hi
    obtain ⟨hi',hw,n,hn,ha,hb,hd,hh⟩ := mem_filter.mp hi
    have hij := mem_range.mp hi'
    have h₁ := sub_nonneg.mpr ha
    have h₂ := sub_nonneg.mpr hb
    have hab := hy.1.inc n hn
    refine ⟨by omega,hw,n,hn,by linarith,by linarith,?_⟩
    have h : splitSurplus W (y n) (y (n+1)) (x (i+1)) ≤ -(s^2/4) := by
      unfold splitSurplus splitRadius
      linarith only [hh,hD,mul_nonneg h₁ h₂,mul_le_mul_of_nonneg_right hd hs.le,
        mul_nonneg h₁ hs.le,mul_nonneg h₂ hs.le]
    have he := splitSurplus_abs (W:=W) hf hl (hy.1.site hn.le) (hy.1.site hn) hab (p:=x (i+1))
      ⟨hx.mem _ (by omega),by constructor <;> linarith⟩
    rw [abs_of_nonpos (h.trans (neg_nonpos.mpr (by positivity)))] at he
    linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)]
  · rw [hy.1.edgeExcess_sum]
    exact sub_le_iff_le_add'.mpr hy.2

end OracleCount.GridCone
