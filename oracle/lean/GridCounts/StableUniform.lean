module
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # One small set of almost profitable splits per realization

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same exceptional event controls every optimizer on that lattice
window. Its probability bound holds for all window lengths at least
one, with a single positive relative tolerance.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def SplitCover (k : ℕ) (u D η : ℝ) (p : Path × Path) (N : Finset ℝ) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    ∀ z ∈ latticeSites 0 u ∩ Ioo 0 (u*k), ∀ i < j,
      splitBand (linePath p) z D η (x i) (x (i+1)) → z ∈ N

theorem stable_cover {A ε q : ℝ} (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ η ∈ Ioc (0:ℝ) 1, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ N : Finset ℝ,
        (N.card:ℝ) ≤ ε*((k:ℝ)*u)*t ∧ SplitCover k u (A/t^4) η p N := by
  obtain ⟨C,hC,h⟩ := splitEvent_sum
  let η := min (q*ε/2/C) 1
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) one_pos,min_le_right ..⟩
  have h₁ : C*η ≤ q*ε/2 := (le_div_iff₀' hC).mp (min_le_left ..)
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    stable_large_scale).const_div_atTop (64*(20*A)^4)
  refine ⟨η,hη,?_⟩
  filter_upwards [h A hA,hz.eventually (gt_mem_nhds (show 0 < q*ε/2 by positivity)),
    self_mem_nhdsWithin] with u hu' hh hu k hk hl
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let F := splitEvent k u (A/t^4) η
  let N := activeSites k hu F
  let b := ε*((k:ℝ)*u)*t
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₂ : 64*(20*A)^4/t^2 < q*ε/2 := hh
  have hs := hu' hu k hk hl η ⟨hη.1.le,hη.2⟩
  have hsum : ∑ z ∈ stableGrid k hu, lineLaw.real (F z) ≤ q*b := by
    have hm : C*η + 64*(20*A)^4/t^2 ≤ q*ε := by linarith only [h₁,h₂]
    exact hs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
      (zero_le_one.trans hl)) ht.le).trans_eq (by unfold b; ring))
  have htail := activeSites_tail k hu hb (measurableSet_splitEvent k hu (A/t^4) η) hsum
  have hcov : ∀ᵐ p ∂lineLaw, SplitCover k u (A/t^4) η p (N p) :=
    splitEvent_cover hu k _ _
  let Z := {p | ¬ SplitCover k u (A/t^4) η p (N p)}
  have hn : lineLaw.real Z = 0 := by
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp hcov,ENNReal.toReal_zero]
  refine ⟨{p | b < ((N p).card:ℝ)} ∪ Z,
    (measureReal_union_le _ _).trans (by rw [hn,add_zero]; exact htail),?_⟩
  intro p hp
  exact ⟨N p,le_of_not_gt (fun h => hp (.inl h)),Classical.byContradiction fun h => hp (.inr h)⟩

end OracleCount.GridCone
