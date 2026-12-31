module
public import GridCounts.StableLocal
import Mathlib.Tactic

/-! # Paying for local disputes outside the turning test

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Every missed site incurs excess on a segment of the competing path.
These segments can overlap, with multiplicity bounded by twice the
number of edges allowed in the through path.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r s R γ : ℝ} {x y z : ℕ → ℝ} {j m n M i : ℕ}
  {N : Finset ℝ} {W : ℝ → ℝ}

theorem localDisputed_charge (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hz : Route S l r z n) (hγ : 0 < γ)
    (h : ∀ i ∈ localDisputed W s R M x j y m, x (i+1) ∉ N →
      ∃ c d : ℕ, d ≤ n ∧ (∀ t ∈ Finset.Ico c d, localSpan x j M i (z t)) ∧
        γ ≤ ∑ t ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (z t) (z (t+1))) :
    ((localDisputed W s R M x j y m).card:ℝ) ≤ N.card +
      2*(M:ℝ)*(pathCost (fee W id 0) z 0 n - segmentValue S l r (fee W id 0))/γ := by
  let I := localDisputed W s R M x j y m
  let P := fun i => x (i+1) ∈ N
  have hc : (I.filter P).card ≤ N.card := by
    refine Finset.card_le_card_of_injOn (fun i => x (i+1)) (fun _ h => (Finset.mem_filter.mp h).2)
      ?_
    intro i hi k hk he
    have h₁ := (mem_localDisputed.mp (Finset.mem_filter.mp hi).1).1
    have h₂ := (mem_localDisputed.mp (Finset.mem_filter.mp hk).1).1
    exact Nat.succ.inj (hx.mono.injOn (show i+1 ≤ j by omega) (show k+1 ≤ j by omega) he)
  change (I.card:ℝ) ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := I) P,Nat.cast_add,← hz.edgeExcess_sum]
  refine add_le_add (Nat.cast_le.mpr hc) (localSpan_bound (y := z) hx hγ ?_ ?_)
  · intro t ht
    exact edgeExcess_nonneg hs (hz.left ▸ hz.mem 0 (Nat.zero_le _)) (hz.site ht.le)
      (hz.site ht) (hz.inc t ht) _
  · intro i hi
    exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

theorem localDisputed_covered (hx : Route S l r x j) (hi : i+2 ≤ j)
    (hN : ∀ p ∈ S ∩ Ioo l r,
      disputedTurn S l r p s R 1 γ W ∨ disputedTurn S l r p s R (-1) γ W → p ∈ N)
    {e : ℝ} (he : R ≤ |e|)
    (h : ∀ σ : ℝ, R ≤ σ*e → disputedTurn S l r (x (i+1)) s R σ γ W) :
    x (i+1) ∈ N := by
  have hi' : i+1 ≤ j := by omega
  have hp : x (i+1) ∈ S ∩ Ioo l r := ⟨hx.mem _ hi',
    (hx.site (show i ≤ j by omega)).2.1.trans_lt (hx.inc i hi'),
    (hx.inc (i+1) hi).trans_le (hx.site hi).2.2⟩
  apply hN _ hp
  rcases le_total 0 e with hn|hp
  · exact .inl (h 1 (by rwa [one_mul,← abs_of_nonneg hn]))
  · exact .inr (h (-1) (by rwa [neg_one_mul,← abs_of_nonpos hp]))

end OracleCount.GridCone
