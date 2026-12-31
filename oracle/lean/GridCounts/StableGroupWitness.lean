module
public import GridCounts.StableGroupConflict
import Mathlib.Tactic

/-! # Realizing a group on a splice between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A splice keeps the outer neighbors and the two ends of the group. Allow for the local excess, the two returns and the chord replacing the middle bins.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem group_witness {u r D h L H s γ η : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ}
    {w : Path × Path} {x y : ℕ → ℝ} {j m i k a f c d : ℕ}
    (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath w) id 0) x j)
    (hy : Route (latticeSites 0 u) 0 r y m)
    (hh : 0 < h) (hL : 0 < L) (hD : L ≤ D) (hs : 0 < s)
    (hik : i ≤ k) (hp : 3*h ≤ y (i+1)-y i) (hq : y (k+1)-y (i+1) ≤ L/4)
    (hgap : y (i+1)-y i + 3*D/4 ≤ y (k+2)-y (k+1))
    (hlong : D ≤ y (k+2)-y (k+1)) (haim : groupAim D h L v w y i k)
    (hcl : slideClear h L (y (i+1)) x j)
    (hp' : returnPair (linePath w) H s x j y m a f c d) (hci : c ≤ i) (hkd : k+2 ≤ d)
    (hγ : 0 < γ) (hη : γ+4*H^2/s+(L/4)^3/12 ≤ η)
    (he : (∑ t ∈ Ico c d, edgeExcess (latticeSites 0 u) 0 (fee (linePath w) id 0)
      (y t) (y (t+1))) ≤ γ) :
    let n := slideIndex h (y (i+1))
    pairConflict (latticeSites 0 u) r D η (n*h) (n*h+L)
      (slideSites hu (n*h+2*h) (n*h+3*h+L/4)) (v n) w := by
  have hf := sampleSites_finite 0 0 r hu
  obtain ⟨haf,hf',hcd,hd,hl,hr⟩ := hp'
  obtain ⟨z,hz,hzy,_,_⟩ := splice_returns hf hx hb hy haf hf' hcd hd hs hl hr he
  let j₁ := a+1+(i-c)
  let j₂ := a+1+(k-c)
  have h₀ : z j₁ = y i := by simpa [j₁,Nat.add_sub_of_le hci] using hzy (i-c) (by omega)
  have h₁ : z (j₁+1) = y (i+1) := by
    simpa only [j₁,← Nat.add_assoc,Nat.add_sub_of_le hci] using hzy (i-c+1) (by omega)
  have h₂ : z (j₂+1) = y (k+1) := by
    simpa only [j₂,← Nat.add_assoc,Nat.add_sub_of_le (hci.trans hik)] using hzy (k-c+1) (by omega)
  have h₃ : z (j₂+2) = y (k+2) := by
    simpa only [j₂,← Nat.add_assoc,Nat.add_sub_of_le (hci.trans hik)] using hzy (k-c+2) (by omega)
  have hx' := hx.turnNear_of_best hf hb ((show 0 ≤ γ+4*H^2/s+(L/4)^3/12 by positivity).trans hη)
  have hcost : γ+4*H^2/s+(z (j₂+1)-z (j₁+1))^3/12 ≤ η := by
    rw [h₁,h₂]
    have hpq := hy.mono.monotoneOn (show i+1 ≤ m by omega) (show k+1 ≤ m by omega)
      (show i+1 ≤ k+1 by omega)
    refine le_trans ?_ hη
    have hpq' := sub_nonneg.mpr hpq
    gcongr
  have hconf := group_conflict (v:=v) (i:=j₁) (k:=j₂) hu hx' hz hh hL hD
    (by unfold j₁ j₂; omega) (by unfold j₂; omega)
    (by rwa [h₁,h₀]) (by rwa [h₂,h₁]) (by rwa [h₁,h₀,h₃,h₂]) (by rwa [h₃,h₂])
    (by simpa only [groupAim,h₁,h₂,h₃] using haim) (by rwa [h₁]) hcost
  simpa only [h₁] using hconf

end OracleCount.GridCone
