module
public import GridCounts.StableSlideAlone
public import GridCounts.StableSlideEnds
public import GridCounts.StableSlideWideRun
public import GridCounts.StableLongScale
import Mathlib.Tactic

/-! # Covering isolated rival edges by the span between their returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the rival span is at most Z, the two exterior gaps supply the
remaining allowance for the optimal span. A longer rival span marks
the original start directly, even if several turns witness it.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def nearbyAlt (W : ℝ → ℝ) (D b ρ H s : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+2 ≤ m ∧
    b ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ D/4 ∧
    D ≤ y (i+2)-y (i+1) ∧ y (i+2)-y (i+1) ≤ 4*D ∧
    (∀ k ≤ j, x k ∉ Set.Ioo (y (i+1)-b) (y (i+1)+ρ)) ∧
    ∃ a f c d, returnPair W H s x j y m a f c d ∧ c ≤ i ∧ i+2 ≤ d ∧ d-c ≤ M

theorem nearbyAlt.cover {S : Set ℝ} {r D b ρ H s Z C : ℝ} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m P M N : ℕ} (hx : Route S 0 r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S 0 r y m)
    (hs : 0 < s) (hZ : Z + 4*H/s ≤ C*D) (hP : P ≤ N) (hM : M ≤ N) (U : Finset ℕ) :
    longExceptions D P (U ∪ nearbyAlt W D b ρ H s M x j y m) y m ⊆
      longExceptions D P (U ∪ isolatedAlt W D b ρ C H s M x j y m) y m ∪ wideStarts Z N y m := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact mem_union_left _ (mem_union_left _ h)
  obtain ⟨hi,v,hv,h⟩ := mem_filter.mp h
  rcases mem_union.mp h with hu|ha
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,v,hv,mem_union_left _ hu⟩))
  obtain ⟨ht,ht',h₁,h₂,h₃,h₄,hgap,a,f,c,d,hp,hc,hd,hm⟩ := mem_filter.mp ha
  rcases le_or_gt (y d-y c) Z with hz|hz
  · have hw := (hp.width_le hs hx hb hy).trans ((add_le_add_left hz _).trans hZ)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,v,hv,mem_union_right _
      (mem_filter.mpr ⟨ht,ht',h₁,h₂,h₃,h₄,hgap,a,f,c,d,hp,hc,hd,hm,hw⟩)⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hi,c,d,hp.2.2.1,by omega,by omega,
    hp.2.2.2.1,hm.trans hM,hz⟩)

end OracleCount.GridCone
