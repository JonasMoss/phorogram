module
public import GridCounts.StableVisitMeetFee
import Mathlib.Tactic

/-! # Counting between meetings away from the rim

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the first and last reference edges need to avoid the rim.
All widths on a section are bounded by its total span.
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

theorem visitSectionBudget.meet {u s : ℝ} (hg : visitSectionBudget (latticeSites 0 u) W D x j v G)
    (hu : 0 < u) (hs : 16*D*max p 0 ≤ s*v)
    (hx : Route (latticeSites 0 u) l r x j) (hab : a < b) (hb : b < j) (hD : x (b+1) - x a ≤ D)
    (hv : 0 < v) (hp : |p| ≤ v) (ho : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hy : BestPath (latticeSites 0 u) (fee V id p) y m) (hcd : c < d) (hd : d < m)
    (hE : y (d+1)-y c ≤ D)
    {e f : ℝ} (he : ∀ i, a ≤ i → i ≤ b+1 → V (x i) = W (x i) - (e + f*x i))
    (hf : ∀ i, c ≤ i → i ≤ d+1 → V (y i) = W (y i) - (e + f*y i))
    (ha : visitMeet V (x a) (x (a+1)) (y c) (y (c+1)))
    (hc : visitMeet V (x b) (x (b+1)) (y d) (y (d+1)))
    (hn : a ∉ rimBins W u s (2*D^2) x j) (hm : b ∉ rimBins W u s (2*D^2) x j) :
    |((b-a:ℕ):ℝ)-((d-c:ℕ):ℝ)| ≤ 2*(G (b+1) - G a) := by
  have ha' := hab.trans hb
  have hc' := hcd.trans hd
  obtain ⟨h₁,h₂⟩ := ha.overlap (hx.inc a ha') (hy.inc c hc')
  obtain ⟨h₃,h₄⟩ := hc.overlap (hx.inc b hb) (hy.inc d hd)
  have hy' := hy.route rfl rfl
  have ha₀ := hx.mono.monotoneOn ha' hb (show a+1 ≤ b+1 by omega)
  have hb₀ := hx.mono.monotoneOn ha'.le hb.le hab.le
  have hc₀ := hy'.mono.monotoneOn hc' hd (show c+1 ≤ d+1 by omega)
  have hd₀ := hy'.mono.monotoneOn hc'.le hd.le hcd.le
  have hl := ha.fee_bound hu hv hs ho hy ha' hc'
    (by linarith only [ha₀,hD]) (by linarith only [hc₀,hE]) (he _ le_rfl (by omega)) (he _ (by omega)
    (by omega)) (hf _ le_rfl (by omega)) (hf _ (by omega) (by omega)) hn
  have hr := hc.fee_bound hu hv hs ho hy hb hd
    (by linarith only [hb₀,hD]) (by linarith only [hd₀,hE]) (he _ hab.le (by omega)) (he _ (by omega)
    le_rfl) (hf _ hcd.le (by omega)) (hf _ (by omega) le_rfl) hm
  apply visit_absorb_half hv (sub_nonneg.mpr (hg.2.1 ha'.le hb (by omega)))
  refine (hg.cross_samples hx hab hb hD hp hy hcd hd he hf h₁ h₂ h₃ h₄).trans ?_
  linarith only [hl,hr]

end OracleCount.GridCone
