module
public import GridCounts.StableRunEnds
public import GridCounts.StableOrder
public import GridCounts.StableOpenReverse
import Mathlib.Tactic

/-! # Exceptions to vertical order

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Exclude the last knot of each run, crossings and bins that touch a
low knot of either path. Every other missed knot transmits the sign
of the separation to the next one.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def orderBad (W : ℝ → ℝ) (h : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  lastMissed x j y m ∪ ((range j).filter fun i => i+1 ∈ crossingBins W y m x j ∪
    hitBins (lowSites W h x j y m ∪ lowSites W h y m x j) x j)

variable {S : Set ℝ} {l r h : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i : ℕ}

theorem Route.orderBad_le (hx : Route S l r x j) (W : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (m : ℕ) :
    (orderBad W h x j y m).card ≤ (lastMissed x j y m).card +
      ((crossingBins W y m x j).card +
        2*((lowSites W h x j y m).card + (lowSites W h y m x j).card)) := by
  let N := lowSites W h x j y m ∪ lowSites W h y m x j
  let I := crossingBins W y m x j ∪ hitBins N x j
  have hc : ((range j).filter fun i => i+1 ∈ I).card ≤ I.card :=
    card_le_card_of_injOn Nat.succ (fun i hi => (mem_filter.mp hi).2) Nat.succ_injective.injOn
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((hx.hitBins_le N).trans (Nat.mul_le_mul_left _ (card_union_le _ _))) _))) _)

theorem Route.order_step (hx : Route S l r x j) (hy : Route S l r y m) (hh : 0 < h)
    (hi : i ∈ missedKnots x j y m) (hg : i ∉ orderBad W h x j y m) :
    i+1 ∈ missedKnots x j y m ∧
    (∃ σ : ℝ, |σ| = 1 ∧ aboveAt W h σ (x (i+1)) y m) ∧
    ∀ σ : ℝ, |σ| = 1 → aboveAt W h σ (x (i+1)) y m →
      OracleCount.GridCone.aboveBin W h σ (x (i+1)) (x (i+2)) y m := by
  obtain ⟨h₁,hij,_⟩ := mem_filter.mp hi
  have hn : i+1 ∈ missedKnots x j y m := by
    by_contra h'
    exact hg (mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩))
  have hc : ∀ n < m, ¬ openCross W (x (i+1)) (x (i+2)) (y n) (y (n+1)) := by
    intro n hnm he
    exact hg (mem_union_right _ (mem_filter.mpr ⟨h₁,mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr hij,n,hnm,he.symm⟩)⟩))
  have ho {z} (hz : z ∈ lowSites W h x j y m ∪ lowSites W h y m x j)
      (hv : z ∈ Icc (x (i+1)) (x (i+2))) : False :=
    hg (mem_union_right _ (mem_filter.mpr ⟨h₁,mem_union_right _
      (mem_filter.mpr ⟨mem_range.mpr hij,z,hz,hv⟩)⟩))
  have hab := hx.inc _ hij
  obtain ⟨a,ha,hal,har⟩ := hy.missing_bracket hx hi
  have ht : h < |W (x (i+1)) - splitChord W (x (i+1)) (y a) (y (a+1))| :=
    lt_of_not_ge fun he => ho (mem_union_left _ (hx.lowSites_mem hy (by omega)
      ha hal har he)) ⟨le_rfl,hab.le⟩
  refine ⟨hn,?_,?_⟩
  · rcases lt_abs.mp ht with ht|ht
    · exact ⟨1,abs_one, a,ha,hal,har,by simpa using ht⟩
    · exact ⟨-1,by simp,a,ha,hal,har,by simpa using ht⟩
  intro σ hσ hs
  refine hy.aboveBin hab hh hσ hs ?_ hc ?_
  · obtain ⟨b,hb,hbl,hbr⟩ := hy.missing_bracket hx hn
    exact ⟨b,hb,hbl,hbr,lt_of_not_ge fun he => ho (mem_union_left _
      (hx.lowSites_mem hy hij hb hbl hbr he)) ⟨hab.le,le_rfl⟩⟩
  intro n hnm hl hr
  exact lt_of_not_ge fun he => ho (mem_union_right _
    (hy.lowSites_mem hx hnm hij hl hr he)) ⟨hl.le,hr.le⟩

end OracleCount.GridCone
