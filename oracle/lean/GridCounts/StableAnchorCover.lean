module
public import GridCounts.StableAnchorScale
import Mathlib.Tactic

/-! # Covering all disputes at large slope changes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The event is a union over the sites and signs. Outside it, a knot
with a large turn in any qualifying path belongs to all of them.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {u T γ σ q : ℝ}

def anchorEvent (k : ℕ) (hu : 0 < u) (T σ γ : ℝ) :=
  ⋃ z ∈ stableGrid k hu, {p | anchorDispute (latticeSites 0 u) 0 (u*k) z T σ γ (linePath p)}

def commonTurns (k : ℕ) (u T γ : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) x j →
    turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) y m →
    ∀ i : ℕ, i+2 ≤ j → T ≤ |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| →
      UsesSite y m (x (i+1))

theorem anchor_cover (k : ℕ) (hu : 0 < u) (T γ : ℝ) :
    {p | ¬commonTurns k u T γ p} ⊆ anchorEvent k hu T 1 γ ∪ anchorEvent k hu T (-1) γ := by
  intro p hp
  by_contra he
  apply hp
  intro x y j m hx hy i hi ht
  by_contra h
  apply he
  have hs : x (i+1) ∈ stableGrid k hu :=
    (sampleSites_finite _ _ _ hu).mem_toFinset.mpr (hx.1.site (by omega))
  rcases le_abs.mp ht with hv|hv
  · exact Or.inl (mem_biUnion hs ⟨⟨x,j,hx,i,hi,rfl,by simpa using hv⟩,y,m,hy,h⟩)
  · exact Or.inr (mem_biUnion hs ⟨⟨x,j,hx,i,hi,rfl,by simpa using hv⟩,y,m,hy,h⟩)

theorem anchor_event_le {n : ℕ} (hu : 0 < u)
    (h : ∀ z, lineLaw.real {p | anchorDispute (latticeSites 0 u) 0 (u*k) z T σ γ (linePath p)} ≤
      exp 1/n * lineLaw.real {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)} +
      32*u^2/(1/10)^4)
    (h₁ : exp 1/n * (∑ z ∈ stableGrid k hu,
      lineLaw.real {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)}) ≤ q/4)
    (h₂ : ((stableGrid k hu).card:ℝ)*(32*u^2/(1/10)^4) ≤ q/4) :
    lineLaw.real (anchorEvent k hu T σ γ) ≤ q/2 := by
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => h z).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  linarith only [h₁,h₂]

end OracleCount.GridCone
