module
public import GridCounts.StableLocalCharge
public import GridCounts.StableSpliceTurn
import Mathlib.Tactic

/-! # Counting local disagreements on either path

For oracle/notes/ratio-one-general.md §8, zero-price stability.
An interval costing at most γ above optimum gives a disputed-turn
test by splicing. On the remaining intervals, the same edge of
the competitor is charged at most 2M times.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r s R γ : ℝ} {x y : ℕ → ℝ} {j m M : ℕ}
  {N : Finset ℝ} {W : ℝ → ℝ}

/-- Count knots present on the optimal path only. The bound M applies
to the optimal segment between common endpoints. -/
theorem localDisputed_opt (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hγ : 0 < γ)
    (hN : ∀ p ∈ S ∩ Ioo l r,
      disputedTurn S l r p s R 1 γ W ∨ disputedTurn S l r p s R (-1) γ W → p ∈ N) :
    ((localDisputed W s R M x j y m).card:ℝ) ≤ N.card +
      2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/γ := by
  refine localDisputed_charge hs hx hy hγ ?_
  intro i hi hn
  obtain ⟨hij,hn',hw,he,a,b,c,d,hai,hib,hbj,hM,hcd,hdm,hl,hr⟩ := mem_localDisputed.mp hi
  refine ⟨c,d,hdm,?_,?_⟩
  · intro t ht
    obtain ⟨hct,htd⟩ := Finset.mem_Ico.mp ht
    have htm := (htd.trans_le hdm).le
    refine ⟨a,b,hai,hib,hbj,hM,?_,?_⟩
    · rw [hl]
      exact hy.mono.monotoneOn (hcd.trans hdm) htm hct
    · rw [hr]
      exact hy.mono htm hdm htd
  · by_contra! hg
    apply hn
    exact localDisputed_covered hx hij hN he fun σ hσ =>
      splice_disputed_opt hs hx hb hy (by omega) hbj hcd hdm hl hr hg.le hai hib hn' hw hσ

/-- Count knots present on the competing path only. Here the bound M
applies to the competing segment between common endpoints. -/
theorem localDisputed_alt (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hγ : 0 < γ)
    (hN : ∀ p ∈ S ∩ Ioo l r,
      disputedTurn S l r p s R 1 γ W ∨ disputedTurn S l r p s R (-1) γ W → p ∈ N) :
    ((localDisputed W s R M y m x j).card:ℝ) ≤ N.card +
      2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/γ := by
  refine localDisputed_charge hs hy hy hγ ?_
  intro i hi hn
  obtain ⟨him,hn',hw,he,c,d,a,b,hci,hid,hdm,hM,hab,hbj,hl,hr⟩ := mem_localDisputed.mp hi
  refine ⟨c,d,hdm,?_,?_⟩
  · intro t ht
    obtain ⟨hct,htd⟩ := Finset.mem_Ico.mp ht
    have htm := (htd.trans_le hdm).le
    exact ⟨c,d,hci,hid,hdm,hM,hy.mono.monotoneOn (hct.trans htm) htm hct,
      hy.mono htm hdm htd⟩
  · by_contra! hg
    apply hn
    exact localDisputed_covered hy him hN he fun σ hσ =>
      splice_disputed_alt hs hx hb hy hab hbj (by omega) hdm hl.symm hr.symm hg.le hci hid hn' hw hσ

end OracleCount.GridCone
