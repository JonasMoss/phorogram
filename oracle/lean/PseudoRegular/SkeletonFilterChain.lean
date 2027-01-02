module

public import PseudoRegular.SkeletonFilterHit
public import PseudoRegular.GlobalChain
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology Function
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Path}
variable {k : ℕ} {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool} {j : ℕ}
  {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

variable {W : ℝ≥0 → Ω → ℝ}

/-- At a genuine hit, the endpoint tests occur infinitely often on
one of the finitely many filtrations. -/
theorem chain_skeleton_path (h : IsBrownianReal W P) {c : ℝ}
    (hy : ∀ᵐ ω ∂P, ∀ u : unitInterval, Y ω u = W u.val.toNNReal ω - c)
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∀ U : ChainRow k → Set ℝ, (∀ i, IsOpen (U i)) →
      ∀ u : ChainRow k → unitInterval, midpointTimes u →
      (∀ i, (u i).val ∈ U i ∩ Ioo 0 1) → (∀ i, Y ω (u i) = 0) →
      ∃ b : ChainRow k → Bool, ∃ᶠ j in atTop, ∃ l q,
        skeletonCells U b j l q ∧
          skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) 0 D b j l := by
  obtain ⟨D,hd,hw⟩ := chain_skeleton h k
  refine ⟨D,hd,?_⟩
  filter_upwards [hw,hy] with ω hω hY U hu u hmid hi hz
  have he (i) : W (u i).val.toNNReal ω = c := sub_eq_zero.mp ((hY (u i)).symm.trans (hz i))
  obtain ⟨b,hb⟩ := hω (fun i => (u i).val) c U hmid he hu hi
  refine ⟨b,hb.mono ?_⟩
  rintro j ⟨l,q,hc,ht⟩
  refine ⟨l,q,hc,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := hc.endpoints i
  dsimp only
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h1.2),
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h2.2),hY,hY,sub_zero,sub_zero]
  exact ht i

/-- A uniform chance on every visible rational configuration promotes
ordinary midpoint hits to robustness against all small perturbations. -/
theorem robust_of_skeleton (h : IsBrownianReal W P) {c : ℝ} (hy : Measurable Y)
    (hw : ∀ᵐ ω ∂P, ∀ u : unitInterval, Y ω u = W u.val.toNNReal ω - c)
    (hu : ∀ i, IsOpen (U i))
    (hl : ∀ D : ℝ, 0 < D → ∃ p : ℝ, 0 < p ∧
      ∀ (b : ChainRow k → Bool) (j : ℕ) (l : ChainRow k → ℤ) (q : ChainRow k → ℚ),
      skeletonCells U b j l q →
      ∀ A : Set Ω, MeasurableSet[skeletonFilter hy U b j] A →
      A ⊆ {ω | skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) 0 D b j l} →
      p * P.real A ≤ P.real (A ∩ (Y ⁻¹' globalChain U))) :
    ∀ᵐ ω ∂P, ∀ u : ChainRow k → unitInterval, midpointTimes u →
      (∀ i, (u i).val ∈ U i ∩ Ioo 0 1) → (∀ i, Y ω (u i) = 0) → Y ω ∈ globalChain U := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D,hd,hs⟩ := chain_skeleton_path h hw k
  obtain ⟨p,hp,hb⟩ := hl D hd
  filter_upwards [hs,skeletonFilter_hit hy hu (globalChain_meas U) hp 0 D hb]
    with ω hω he u hmid hi hz using he (hω U hu u hmid hi hz)

end OracleCount.PseudoRegular
