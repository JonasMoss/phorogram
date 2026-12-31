module
public import GridCounts.StableSite
public import GridCounts.ConeUnique
import Mathlib.Tactic

/-! # Identifying a split shell using one optimum

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Under uniqueness of the first edge on every subinterval, an edge
of one optimal path occurs in every optimal path with those ends.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem splitShell_of_optimal {S : Set ℝ} {l r p D η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {i j : ℕ} (hf : uniqueFirst S (fee W id 0)) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hi : i < j) (hp : p ∈ S)
    (he : splitBand W p D η (x i) (x (i+1))) : splitShell S l r p D η W := by
  refine ⟨⟨hp,((hx.site hi.le).2.1.trans_lt he.1),
    (he.2.1.trans_le (hx.site hi).2.2)⟩,?_⟩
  intro y m hy ho
  have hkn := hf.knots hb ho (hx.left.trans hy.left.symm) (hx.right.trans hy.right.symm)
  obtain ⟨a,ha,h₁⟩ := hkn.subset (show x i ∈ x '' Iic j from ⟨i,hi.le,rfl⟩)
  obtain ⟨b,hb',h₂⟩ := hkn.subset (show x (i+1) ∈ x '' Iic j from ⟨i+1,hi,rfl⟩)
  change a ≤ m at ha
  change b ≤ m at hb'
  have hab : a < b := by
    by_contra! h
    have h' := hy.mono.monotoneOn hb' ha h
    rw [h₁,h₂] at h'
    exact (hx.inc i hi).not_ge h'
  have hnext : b = a+1 := by
    by_contra hn
    have hlt : a+1 < b := by omega
    obtain ⟨c,hc,h₃⟩ := hkn.symm.subset (show y (a+1) ∈ y '' Iic m from
      ⟨a+1,hab.trans_le hb',rfl⟩)
    rcases le_or_gt c i with h|h
    · have h' := hx.mono.monotoneOn hc hi.le h
      rw [h₃,← h₁] at h'
      exact (hy.inc _ (hab.trans_le hb')).not_ge h'
    · have h' := hx.mono.monotoneOn (show i+1 ≤ j from hi) hc h
      rw [h₃,← h₂] at h'
      exact (ho.mono hlt hb').not_ge h'
  refine ⟨a,hab.trans_le hb',?_⟩
  rw [← hnext,h₁,h₂]
  exact he

end OracleCount.GridCone
