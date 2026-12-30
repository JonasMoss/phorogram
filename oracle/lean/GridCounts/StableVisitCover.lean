module
public import GridCounts.StableVisitDrift
public import GridCounts.StableVisitContact
public import GridCounts.StableVisitNoise
public import GridCounts.StableRampChord
import Mathlib.Tactic

/-! # Covering visits deep inside an optimal bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The avoiding optimum may be different for every occupied cell.
A cell either has large noise or supplies an exterior prediction.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def deepVisitAt (u L D v : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  ∃ x j, Route (latticeSites 0 u) 0 L x j ∧
    BestPath (latticeSites 0 u) (fee W id v) x j ∧ deepVisit D x j i

def deepVisitOpt (u L D : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  deepVisitAt u L D 0 W i

theorem visit_cover_by {u v L D P K η κ ε : ℝ} {p : Path × Path} {N : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hp : P*√D ≤ 1) (h₁ : (κ*√u + D^2/4)^2 ≤ η/4*u)
    (h₂ : ((K+3)*√D)^2*(N*u) ≤ η/4*D^2)
    {y : ℕ → ℝ} {m : ℕ} (hy : Route (latticeSites 0 u) 0 L y m)
    (hx : ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 L x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id v) x j →
      (∀ i ≤ j, ∀ l ≤ j, |linePath p (x i)-linePath p (x l)| ≤ P*|x i-x l|) ∧
      ∀ z ∈ Icc 0 L, |rampHeight (linePath p) x j z - rampHeight (linePath p) y m z| ≤
        min (κ*√u) (√D))
    (hn : (((occupiedCells D y m).filter (visitCellNoise u D K (linePath p))).card:ℝ)
      ≤ ε/2/√D)
    {F : ℕ → Prop} (hc : (((range (⌊L/D⌋₊+1)).filter F).card:ℝ) ≤ ε/2/√D)
    (hdet : ∀ ⦃i : ℕ⦄ ⦃x : ℕ → ℝ⦄ ⦃j s : ℕ⦄ ⦃b : ℝ⦄, Route (latticeSites 0 u) 0 L x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id v) x j → s < j →
      b ∈ latticeSites 0 u ∩ Icc 0 L → i*D ≤ b → b < i*D+D →
      x s + D ≤ i*D → i*D+2*D+D ≤ x (s+1) →
      (|splitChord (linePath p) b (x s) (x (s+1)) - linePath p b| + D^2/4)^2 ≤ η/4*u →
      (splitChord (linePath p) (i*D+2*D) (x s) (x (s+1)) - linePath p (i*D+2*D))^2*(N*u)
        ≤ η/4*D^2 → F i) :
    (((occupiedCells D y m).filter (deepVisitAt u L D v (linePath p))).card:ℝ) ≤ ε/√D := by
  let U := (occupiedCells D y m).filter (visitCellNoise u D K (linePath p))
  let V := (range (⌊L/D⌋₊+1)).filter F
  have hsub : (occupiedCells D y m).filter (deepVisitAt u L D v (linePath p)) ⊆ U ∪ V := by
    intro i hi
    obtain ⟨hocc,x,j,hr,hb,s,hs,hl,hr'⟩ := mem_filter.mp hi
    by_cases hn' : visitCellNoise u D K (linePath p) i
    · exact mem_union_left _ (mem_filter.mpr ⟨hocc,hn'⟩)
    obtain ⟨l,hl',he⟩ := mem_image.mp hocc
    have hlm := Nat.le_of_lt_succ (mem_range.mp hl')
    have hsite := hy.site hlm
    have hleft : (i:ℝ)*D ≤ y l := by
      rw [← he]
      exact (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg hsite.2.1 hD.le))
    have hright : y l < i*D+D := by
      rw [← he]
      simpa [add_mul] using (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (y l / D))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩)
    · rw [← he]
      exact Nat.floor_mono (div_le_div_of_nonneg_right hsite.2.2 hD.le)
    obtain ⟨hslope,hheight⟩ := hx hr hb
    have h := hheight _ hsite.2
    rw [hr.rampHeight_chord _ hs (by linarith : x s ≤ y l) (by linarith),
      hy.rampHeight_knot _ hlm] at h
    obtain ⟨h,h'⟩ := le_min_iff.mp h
    refine hdet hr hb hs hsite hleft hright hl hr' ?_ ?_
    · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 2).trans h₁
    have he' := visit_drift (K:=K) hD hl hr' hleft hright (hslope _ hs _ hs.le) hp h'
      (le_of_not_gt fun e => hn' ⟨y l,⟨hsite.1,hleft,hright⟩,e⟩)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₂
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) he' 2)
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le U V))
  rw [Nat.cast_add] at h
  exact h.trans ((add_le_add hn hc).trans_eq (by ring))

theorem visit_cover {u L D P K η κ ε : ℝ} {p : Path × Path} {N : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hp : P*√D ≤ 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hN : (N:ℝ)*u ≤ η*D) (h₁ : (κ*√u + D^2/4)^2 ≤ η/4*u)
    (h₂ : ((K+3)*√D)^2*(N*u) ≤ η/4*D^2)
    {y : ℕ → ℝ} {m : ℕ} (hy : Route (latticeSites 0 u) 0 L y m)
    (hx : ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 L x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
      (∀ i ≤ j, ∀ l ≤ j, |linePath p (x i)-linePath p (x l)| ≤ P*|x i-x l|) ∧
      ∀ z ∈ Icc 0 L, |rampHeight (linePath p) x j z - rampHeight (linePath p) y m z| ≤
        min (κ*√u) (√D))
    (hn : (((occupiedCells D y m).filter (visitCellNoise u D K (linePath p))).card:ℝ)
      ≤ ε/2/√D)
    (hc : (((range (⌊L/D⌋₊+1)).filter fun i : ℕ => p ∈ longBridgeCell (latticeSites 0 u)
      L (i*D) (i*D+2*D) u (D^2/4) η N).card:ℝ) ≤ ε/2/√D) :
    (((occupiedCells D y m).filter (deepVisitOpt u L D (linePath p))).card:ℝ) ≤ ε/√D := by
  refine visit_cover_by (v:=0) hu hD hp h₁ h₂ hy hx hn hc ?_
  intro i x j s b hr hb hs hsite hleft hright hl hr' he hf
  exact hr.visit_contact hb hs hu hD hη hη' hN hsite hleft hright hl hr' he hf

end OracleCount.GridCone
