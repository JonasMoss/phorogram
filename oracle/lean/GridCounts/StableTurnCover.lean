module
public import GridCounts.StableTurnMean
public import GridCounts.StableLocalCount
import Mathlib.Tactic

/-! # Uniform control of turns with a cheap detour

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Either sign of chord deviation is allowed. The set covers every
site satisfying the two-path test in the given realization.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a B ε q : ℝ}

def TurnCover (k : ℕ) (u s R γ : ℝ) (p : Path × Path) (N : Finset ℝ) : Prop :=
  ∀ z ∈ latticeSites 0 u ∩ Ioo 0 (u*k),
    disputedTurn (latticeSites 0 u) 0 (u*k) z s R 1 γ (linePath p) ∨
      disputedTurn (latticeSites 0 u) 0 (u*k) z s R (-1) γ (linePath p) → z ∈ N

theorem stable_turn_cover (ha : 0 < a) (hB : 0 < B) (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ N : Finset ℝ,
        (N.card:ℝ) ≤ ε*((k:ℝ)*u)*t ∧ TurnCover k u (B/t^2) (a/t^4) (g/t^6) p N := by
  obtain ⟨g,hg,hm⟩ := turnEvent_small ha hB (half_pos hε) (half_pos hq)
  refine ⟨g,hg,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hm hu k hk hl
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let N (σ : ℝ) := activeSites k hu (turnEvent k u (B/t^2) (a/t^4) σ (g/t^6))
  let E (σ : ℝ) := {p | ε/2*((k:ℝ)*u)*t < ((N σ p).card:ℝ)}
  have hprob (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (E σ) ≤ q/2 := hm hu k hk hl σ hσ
  refine ⟨E 1 ∪ E (-1),(measureReal_union_le _ _).trans
    ((add_le_add (hprob 1 (by simp)) (hprob (-1) (by simp))).trans_eq (add_halves q)),?_⟩
  intro p hp
  obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬(p ∈ E 1 ∨ p ∈ E (-1)) from hp)
  refine ⟨N 1 p ∪ N (-1) p,?_,?_⟩
  · have hle (σ : ℝ) (hh : p ∉ E σ) :
        ((N σ p).card:ℝ) ≤ ε/2*((k:ℝ)*u)*t := le_of_not_gt hh
    refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add (hle 1 h₁) (hle (-1) h₂)).trans_eq (by unfold t; ring)
  · intro z hz h
    have hi : z ∈ stableGrid k hu := (sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mpr
      ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
    exact Finset.mem_union.mpr (h.imp (fun h => Finset.mem_filter.mpr ⟨hi,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨hi,h⟩))

end OracleCount.GridCone
