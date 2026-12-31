module
public import GridCounts.StableGroupWitness
import Mathlib.Tactic

/-! # Counting the first knots of groups between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge a group to its cell if the local excess is small, and otherwise to the total excess on the rival. Each eligible incoming bin gives a different cell.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem group_assign {u r D h L H s : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ}
    {w : Path × Path} {x y : ℕ → ℝ} {j m M : ℕ} {I : Finset ℤ} {U A : Finset ℕ}
    (hy : Route (latticeSites 0 u) 0 r y m) (hh : 0 < h) (hD : L ≤ D)
    (hsub : A ⊆ I.biUnion fun z => groupTest D h L (fun i W => v i W+z) w H s M x j y m)
    (hm : ∀ i ∈ A, slideIndex h (y (i+1)) ∈ U) : A.card ≤ U.card := by
  let n (i : ℕ) := slideIndex h (y (i+1))
  have hlt {i l : ℕ} (hi : i ∈ A) (hl : l ∈ A) (hil : i < l) : n i ≠ n l := by
    obtain ⟨_,_,hi'⟩ := mem_biUnion.mp (hsub hi)
    obtain ⟨_,_,hl'⟩ := mem_biUnion.mp (hsub hl)
    obtain ⟨_,k,hik,hk,hp,_,_,hw,_⟩ := mem_filter.mp hi'
    obtain ⟨_,t,hlt,ht,hq,_,_,hw',_⟩ := mem_filter.mp hl'
    have hp' : n i*h+2*h ≤ y (i+1) := (group_position hy hh hD hik hk hp hw).2.1
    have hq' : y (l+1) < n l*h+3*h := (group_position hy hh hD hlt ht hq hw').2.2.1
    have hle := hy.mono.monotoneOn (show i+1 ≤ m by omega) (show l ≤ m by omega) hil
    intro heq
    rw [heq] at hp'
    linarith only [hp',hq',hle,hq,hh]
  refine card_le_card_of_injOn n hm ?_
  intro i hi l hl heq
  exact le_antisymm (le_of_not_gt fun h => hlt hl hi h heq.symm)
      (le_of_not_gt fun h => hlt hi hl h heq)

theorem group_count {u r D h L H s γ η : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ}
    {w : Path × Path} {x y : ℕ → ℝ} {j m N M : ℕ} {I : Finset ℤ} {U : Finset ℕ}
    (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath w) id 0) x j)
    (hy : Route (latticeSites 0 u) 0 r y m)
    (hh : 0 < h) (hL : 0 < L) (hD : L ≤ D) (hs : 0 < s) (hN : L = N*h)
    (hγ : 0 < γ) (hη : γ+4*H^2/s+(L/4)^3/12 ≤ η)
    (hU : ∀ a ∈ I, ∀ i ∈ slideInterior r h L, (i+2)/N ∈ occupiedCells L y m →
      |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
      ∀ hu : 0 < u, pairConflict (latticeSites 0 u) r D η (i*h) (i*h+L)
        (slideSites hu (i*h+2*h) (i*h+3*h+L/4)) (fun W => v i W + a) w → i ∈ U) :
    ((I.biUnion fun z => groupTest D h L (fun i W => v i W+z) w H s M x j y m).card:ℝ) ≤
      U.card + 2*(M:ℝ)*(pathCost (fee (linePath w) id 0) y 0 m -
        segmentValue (latticeSites 0 u) 0 r (fee (linePath w) id 0))/γ := by
  let V := I.biUnion fun z => groupTest D h L (fun i W => v i W+z) w H s M x j y m
  let n (i : ℕ) := slideIndex h (y (i+1))
  let A := V.filter fun i => n i ∈ U
  have hA : A.card ≤ U.card :=
    group_assign (A:=A) (I:=I) (v:=v) (w:=w) (x:=x) (j:=j) (H:=H) (s:=s) (M:=M)
      hy hh hD (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  refine le_trans ?_ (add_le_add (Nat.cast_le.mpr hA) le_rfl)
  refine slide_charge (I:=V) (U:=A) (W:=linePath w) (M:=M) (sampleSites_finite _ _ _ hu) hy hy hγ ?_
  intro i hi hn
  obtain ⟨b,hb',hi'⟩ := mem_biUnion.mp hi
  obtain ⟨_,k,hik,hk,hp,hq,hgap,hw,haim,hcl,a,f,c,d,hr,hci,hkd,hM⟩ := mem_filter.mp hi'
  have hcd := hr.2.2.1
  have hd := hr.2.2.2.1
  refine ⟨c,d,hd,?_,?_⟩
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
    have ht' := (ht₂.trans_le hd).le
    exact ⟨c,d,hci,by omega,hd,hM,hy.mono.monotoneOn (hcd.trans hd) ht' ht₁,hy.mono ht' hd ht₂⟩
  by_contra! hg
  obtain ⟨he,_,_,hn'⟩ := group_position hy hh hD hik hk hp hw
  have hconf := group_witness (v:=fun t W => v t W+b) hu hx hb hy hh hL hD hs hik
    hp hq hgap hw haim hcl hr hci hkd hγ hη hg.le
  have hocc := slideIndex_occupied (x:=y) (h:=h) (i:=i) (show i+2 ≤ m by omega) he hN
  have hiU : n i ∈ U := hU b hb' (n i) hn' hocc haim.1 hu hconf
  exact hn (mem_filter.mpr ⟨hi,hiU⟩)

end OracleCount.GridCone
