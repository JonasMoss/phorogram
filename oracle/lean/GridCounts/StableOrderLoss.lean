module
public import GridCounts.StableOrderRun
import Mathlib.Tactic

/-! # Counting the exceptions on both paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a separate cutoff N for distances between common ends.
The separation need only be proved at the largest requested margin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r h a : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m M N : ℕ}

theorem orderedKnots_mono {g : ℝ} (hg : g ≤ h) :
    orderedKnots W h M x j y m ⊆ orderedKnots W g M x j y m := by
  intro i hi
  obtain ⟨hi,hij,σ,hσ,hr⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,hij,σ,hσ,?_⟩
  intro v hv
  obtain ⟨⟨n,hn,hl,hr',ht⟩,⟨b,hb,h₁,h₂,hs⟩,hc⟩ := hr v hv
  exact ⟨⟨n,hn,hl,hr',hg.trans_lt ht⟩,⟨b,hb,h₁,h₂,hg.trans_lt hs⟩,
    fun c h' h'' h''' => hg.trans_lt (hc c h' h'' h''')⟩

theorem Route.orderedKnots_loss (hx : Route S l r x j) (hy : Route S l r y m)
    (hh : 0 < h) (hM : 0 < M) (hN : 0 < N)
    (hj : (j:ℝ)/N ≤ a) (hm : (m:ℝ)/N ≤ a)
    (hn : ((nearKnots N x j y m).card:ℝ) + (nearKnots N y m x j).card ≤ a)
    (hc : ((crossingBins W x j y m).card:ℝ) + (crossingBins W y m x j).card ≤ a)
    (hs : ((missedKnots x j y m).card:ℝ) ≤ (heightOff W h x j y m).card + a)
    (hs' : ((missedKnots y m x j).card:ℝ) ≤ (heightOff W h y m x j).card + a) :
    ((missedKnots x j y m).card:ℝ) + (missedKnots y m x j).card ≤
      (orderedKnots W h M x j y m).card + ((orderedKnots W h M y m x j).card:ℝ) +
      M*(12*a) := by
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (hx.orderBad_le W h y m)
  have hb' := Nat.cast_le (α:=ℝ) |>.mpr (hy.orderBad_le W h x j)
  push_cast at hb hb'
  have hl : ((orderBad W h x j y m).card:ℝ) + (orderBad W h y m x j).card ≤ 12*a := by
    linarith only [hb,hb',hs,hs',hn,hc,hj,hm,hx.lowSites_le hy W h,hy.lowSites_le hx W h,
      hx.lastMissed_le hy hN,hy.lastMissed_le hx hN]
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (hx.orderedKnots_count hy W hh hM)
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (hy.orderedKnots_count hx W hh hM)
  push_cast at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) M)]

end OracleCount.GridCone
