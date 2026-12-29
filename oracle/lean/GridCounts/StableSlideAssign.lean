module
public import GridCounts.StableSlideKnot
import Mathlib.Tactic

/-! # Distinct cells for disputed long edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge each marked long edge to its own test. The incoming widths
separate consecutive charges even when the cells overlap or the
marking directions differ.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u r D γ h L : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ} {w : Path × Path}
  {x : ℕ → ℝ} {j i N : ℕ}

theorem slideRival.conflict (hu : 0 < u)
    (hr : slideRival (latticeSites 0 u) r γ h L (linePath w) x i)
    (he : slideEligible D h L v w x i) (hx : Route (latticeSites 0 u) 0 r x j)
    (hi : i+2 ≤ j) (hh : 0 < h) (hD : L ≤ D) :
    let a := slideIndex h (x (i+1))
    slideConflict (latticeSites 0 u) r D γ (a*h) (a*h+L)
      (slideSites hu (a*h+2*h) (a*h+3*h)) (v a) w := by
  intro a
  obtain ⟨_,hl,hu',_⟩ := he.position hx hi hh hD
  obtain ⟨z,y,k,m,t,hz,hy,ht,ht₀,ht₁,ht₂,hclear⟩ := hr
  refine ⟨z,y,k,m,t,hz,hy,⟨hy.1.left,hy.1.right,?_,hy.1.inc⟩,ht,?_,?_,?_⟩
  · intro n hn
    refine ⟨hy.1.mem n hn,fun hm => hclear n hn ?_⟩
    constructor <;> linarith only [hl,hu',hh,hm.1,hm.2]
  · rw [ht₁,mem_slideSites]
    exact ⟨hx.mem _ (by omega),hl,hu'.le⟩
  · intro n hn hne hm
    rcases lt_or_gt_of_ne hne with hn'|hn'
    · have hm' := hz.1.mono.monotoneOn hn (show t ≤ k by omega) (show n ≤ t by omega)
      linarith only [hm',ht₀,he.1,hu',hm.1]
    have hm' := hz.1.mono.monotoneOn ht hn (show t+2 ≤ n by omega)
    linarith only [hm',ht₂,he.2.2.1,hl,hm.2,hh,hD]
  rw [ht₀,ht₁,ht₂]
  exact ⟨he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.2⟩

theorem slideKnots_assign_many (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 r x j)
    (hh : 0 < h) (hD : L ≤ D) (hL : L = N*h) (A : Finset ℤ) {I : Finset ℕ}
    (hm : ∀ z ∈ A, ∀ a ∈ slideInterior r h L, (a+2)/N ∈ occupiedCells L x j →
      |slideDir D (v a (outsideTrace (a*h) (a*h+L) w) + z)| * √L ≤ 1 →
      slideConflict (latticeSites 0 u) r D γ (a*h) (a*h+L)
        (slideSites hu (a*h+2*h) (a*h+3*h)) (fun W => v a W + z) w → a ∈ I) :
    (A.biUnion fun z => slideKnots (latticeSites 0 u) r D γ h L
      (fun a W => v a W + z) w x j).card ≤ I.card := by
  refine card_le_card_of_injOn (fun i => slideIndex h (x (i+1))) ?_ ?_
  · intro i hi
    obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
    obtain ⟨_,hi,he,hr⟩ := mem_filter.mp hi
    obtain ⟨ha,_,_,ha'⟩ := he.position hx hi hh hD
    exact hm z hz _ ha' (slideIndex_occupied hi ha hL) he.2.2.2.2.2.1
      (hr.conflict hu he hx hi hh hD)
  have hlt {v₁ v₂ : ℕ → (ℝ → ℝ) → ℤ} (i k : ℕ) (hi : i+2 ≤ j) (hk : k+2 ≤ j)
      (he : slideEligible D h L v₁ w x i) (hf : slideEligible D h L v₂ w x k)
      (hik : i < k) : slideIndex h (x (i+1)) ≠ slideIndex h (x (k+1)) := by
    intro heq
    have hl := (he.position hx hi hh hD).2.1
    rw [heq] at hl
    have hr := (hf.position hx hk hh hD).2.2.1
    have hx' := hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega) hik
    linarith only [hl,hr,hx',hh,hf.1]
  intro i hi k hk heq
  obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
  obtain ⟨_,_,hk⟩ := mem_biUnion.mp hk
  obtain ⟨_,hi,he,_⟩ := mem_filter.mp hi
  obtain ⟨_,hk,hf,_⟩ := mem_filter.mp hk
  exact le_antisymm (le_of_not_gt fun h => hlt _ _ hk hi hf he h heq.symm)
    (le_of_not_gt fun h => hlt _ _ hi hk he hf h heq)

theorem slideKnots_assign (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 r x j)
    (hh : 0 < h) (hD : L ≤ D) (hL : L = N*h) {I : Finset ℕ}
    (hm : ∀ a ∈ slideInterior r h L, (a+2)/N ∈ occupiedCells L x j →
      |slideDir D (v a (outsideTrace (a*h) (a*h+L) w))| * √L ≤ 1 →
      slideConflict (latticeSites 0 u) r D γ (a*h) (a*h+L)
        (slideSites hu (a*h+2*h) (a*h+3*h)) (v a) w → a ∈ I) :
    (slideKnots (latticeSites 0 u) r D γ h L v w x j).card ≤ I.card := by
  have hm' := slideKnots_assign_many (v := v) (γ := γ) (w := w) (I := I)
    hu hx hh hD hL {0} (by simpa using hm)
  simpa only [singleton_biUnion,add_zero] using hm'

end OracleCount.GridCone
