module
public import GridCounts.StableVisitCutFee
import Mathlib.Tactic

/-! # Count between crossings of two reoptimized samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Two cuts are absorbed in the same budget increment, including
when the two polygonal sections have no common knot.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {a b c d j m : ℕ}
variable {T : Set ℝ} {l r p D v : ℝ} {W V : ℝ → ℝ} {G : ℕ → ℝ}

theorem visitSectionBudget.cuts (hg : visitSectionBudget S W D x j v G)
    (hx : Route S l r x j) (hab : a < b) (hb : b < j) (hD : x (b+1) - x a ≤ D)
    (hv : 0 < v) (hp : |p| ≤ v) (ho : BestPath S (fee W id 0) x j)
    (hy : BestPath S (fee V id p) y m) (hcd : c < d) (hd : d < m)
    {e f : ℝ} (he : ∀ i, a ≤ i → i ≤ b+1 → V (x i) = W (x i) - (e + f*x i))
    (hf : ∀ i, c ≤ i → i ≤ d+1 → V (y i) = W (y i) - (e + f*y i))
    (ha : visitCut V p v (x a) (x (a+1)) (y c) (y (c+1)))
    (hc : visitCut V p v (x b) (x (b+1)) (y d) (y (d+1))) :
    |((b-a:ℕ):ℝ)-((d-c:ℕ):ℝ)| ≤ 2*(G (b+1) - G a) := by
  have ha' := hab.trans hb
  have hc' := hcd.trans hd
  obtain ⟨h₁,h₂⟩ := ha.overlap (hx.inc a ha') (hy.inc c hc')
  obtain ⟨h₃,h₄⟩ := hc.overlap (hx.inc b hb) (hy.inc d hd)
  have hl := ha.fee_bound hv ho hy ha' hc' (he _ le_rfl (by omega)) (he _ (by omega)
    (by omega)) (hf _ le_rfl (by omega)) (hf _ (by omega) (by omega))
  have hr := hc.fee_bound hv ho hy hb hd (he _ hab.le (by omega)) (he _ (by omega)
    le_rfl) (hf _ hcd.le (by omega)) (hf _ (by omega) le_rfl)
  apply visit_absorb_half hv (sub_nonneg.mpr (hg.2.1 ha'.le hb (by omega)))
  refine (hg.cross_samples hx hab hb hD hp hy hcd hd he hf h₁ h₂ h₃ h₄).trans ?_
  linarith only [hl,hr]

end OracleCount.GridCone
