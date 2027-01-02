module
public import GridCounts.StableTollDouble
import Mathlib.Tactic

/-! # Total savings over disjoint intervals with small doubled-price gains

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
One common constrained minimum pays for all the substitutions, even
when the interval endpoints are chosen from the observed path.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

/-- The bound holds for every disjoint family selected after sampling. -/
def tollLight (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v γ e : ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (f g : ι → ℕ),
    (∀ i ∈ I, f i < g i ∧ g i ≤ j ∧ tollLocal S W x (f i) (g i) (2*v) ≤ γ) →
    (∀ i ∈ I, ∀ k ∈ I, i ≠ k → g i < f k ∨ g k < f i) →
    ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤ e*|v|

theorem visitTurnCover.toll_light {e : ℝ} (hc : visitTurnCover S l r 0 s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ) (hx : Route S l r x j)
    (ox : BestPath S (fee W id 0) x j)
    (h : ∀ ⦃y m⦄, Route S l r y m →
      pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j →
      (N.card:ℝ) + (badTriple W s R x j).card + (badTriple W s R y m).card ≤ e) :
    tollLight S W x j v γ e := by
  intro ι I f g hi hdis
  let L (i : ι) := x (f i)
  let U (i : ι) := x (g i)
  have hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → U i < L k ∨ U k < L i := by
    intro i h k h' hn
    exact (hdis i h k h' hn).imp (hx.mono (hi i h).2.1 ((hi k h').1.le.trans (hi k h').2.1) ·)
      (hx.mono (hi k h').2.1 ((hi i h).1.le.trans (hi i h).2.1) ·)
  let P := I.image L ∪ I.image U
  have hl (i) (h : i ∈ I) : L i < U i :=
    hx.mono ((hi i h).1.le.trans (hi i h).2.1) (hi i h).2.1 (hi i h).1
  have hp : viaSites P x j := by
    intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
      exact ⟨f i,(hi i hi₀).1.le.trans (hi i hi₀).2.1,rfl⟩
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
    exact ⟨g i,(hi i hi₀).2.1,rfl⟩
  obtain ⟨y,m,hy,hpy,hle,ho⟩ := hx.visit_reset_pins hs hp (fee W id v)
  let A := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
  have hh (i) (h : i ∈ I) : tollLocal S W x (f i) (g i) v ≤
      ((visitInside A (L i) (U i)).card:ℝ) * |v| := by
    obtain ⟨c,hc',he⟩ := hpy (L i) (mem_union_left _ (mem_image_of_mem L h))
    obtain ⟨d,hd',he'⟩ := hpy (U i) (mem_union_right _ (mem_image_of_mem U h))
    have hcd := (hy.mono.le_iff_le hc' hd').mp ((he.trans_lt (hl i h)).trans_eq he'.symm).le
    refine hc.toll_local hs hg hx ox (hi i h).1.le (hi i h).2.1 hcd hd' he he'
      (ho c d hcd hd' ?_) (hi i h).2.2
    intro p hmem
    rw [he,he']
    rcases mem_union.mp hmem with hmem|hmem
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
      by_cases heq : i = k
      · exact .inl (by rw [heq])
      exact (hd i h k hk heq).elim (fun h => .inr h.le) (fun h => .inl ((hl k hk).trans h).le)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
    by_cases heq : i = k
    · exact .inr (by rw [heq])
    exact (hd i h k hk heq).elim (fun h => .inr (h.trans (hl k hk)).le) (fun h => .inl h.le)
  have hsum := sum_le_sum hh
  rw [← sum_mul] at hsum
  have hA : A.card ≤ N.card + (badTriple W s R x j).card + (badTriple W s R y m).card :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  have hA' := (visitInside.sum hd A).trans (Nat.cast_le.mpr hA)
  push_cast at hA'
  exact hsum.trans (mul_le_mul_of_nonneg_right (hA'.trans (h hy hle)) (abs_nonneg _))

end OracleCount.GridCone
