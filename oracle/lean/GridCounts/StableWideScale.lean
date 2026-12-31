module
public import GridCounts.StableAnchorMeas
public import GridCounts.StableAnchorCover
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Width-dependent comparison at a disputed slope change

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow larger shifts of a site when both incident bins are long.
The density correction still vanishes after summing over the grid.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {R q b T t u : ℝ}

def wideEvent (k : ℕ) (hu : 0 < u) (T b σ γ : ℝ) :=
  ⋃ z ∈ stableGrid k hu, {p | anchorWide (latticeSites 0 u) 0 (u*k) z T b σ γ (linePath p)}

def commonWideTurns (k : ℕ) (u T b γ : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) x j →
    turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) y m →
    ∀ i : ℕ, i+2 ≤ j → b ≤ x (i+1)-x i → b ≤ x (i+2)-x (i+1) →
      T ≤ |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| → UsesSite y m (x (i+1))

theorem wide_cover (k : ℕ) (hu : 0 < u) (T b γ : ℝ) :
    {p | ¬commonWideTurns k u T b γ p} ⊆ wideEvent k hu T b 1 γ ∪ wideEvent k hu T b (-1) γ := by
  intro p hp
  by_contra he
  apply hp
  intro x y j m hx hy i hi hl hr ht
  by_contra h
  apply he
  have hs : x (i+1) ∈ stableGrid k hu :=
    (sampleSites_finite _ _ _ hu).mem_toFinset.mpr (hx.1.site (by omega))
  rcases le_abs.mp ht with hv|hv
  · exact Or.inl (mem_biUnion hs ⟨⟨x,j,hx,i,hi,rfl,hl,hr,by simpa using hv⟩,y,m,hy,h⟩)
  · exact Or.inr (mem_biUnion hs ⟨⟨x,j,hx,i,hi,rfl,hl,hr,by simpa using hv⟩,y,m,hy,h⟩)

theorem wide_cutoff (hu : 0 < u) (ht : 40 ≤ t) (hut : u*t^5 = 1)
    (hT : 0 < T) (hb : 0 < b) (hTb : T*b ≤ 1/t^4) :
    10*(T*b/4)*(1/(20*1*t)) + 20*(T*b/4)^2 ≤ u := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have hh : T*b/4 ≤ 1/t^4 := by linarith only [hTb,mul_pos hT hb]
  refine le_trans ?_ (stable_cutoff one_pos hu ht' hut (by simpa using ht))
  gcongr

theorem wide_tail (hu : 0 < u) (ht : 1 ≤ t) (hut : u*t^5 = 1) (hk : 0 < k)
    (hr : (k:ℝ)*u ≤ R) (h : 64*(20*1)^4/t*R ≤ q/4) :
    ((stableGrid k hu).card:ℝ)*(32*u^2/(1/(20*1*t))^4) ≤ q/4 := by
  have ht' := zero_lt_one.trans_le ht
  refine (mul_le_mul_of_nonneg_right (stableGrid_card k hu) (by positivity)).trans
    ((stable_scale_tail one_pos hu ht hut hk).trans ?_)
  rw [show 64*(20*1)^4/t^2*((k:ℝ)*u)*t = 64*(20*1)^4/t*((k:ℝ)*u) by field_simp]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans h

end OracleCount.GridCone
