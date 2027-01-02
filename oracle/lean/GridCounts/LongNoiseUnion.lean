module
public import GridCounts.LongNoiseGrid
public import GridCounts.ConeSampleCentre
public import GridCounts.WindowAdjacentMerge
public import Count.Condition
import Mathlib.Tactic

/-! # One exceptional set for all grid subintervals

For oracle/notes/ratio-one-general.md, §2, Long bins. A Poisson
bound for each fixed interval transfers to a fixed-size sample
and to any fixed offset of the grid. The union need only include
ordered endpoint pairs from the finite grid in [0,1].
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem long_grid_union {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {n : ℕ} {a G C p t η : ℝ} (Q : ℝ → ℝ → Batch → Prop) (hg : 0 < G) (hgn : G ≤ n) (ht : 0 < t)
    (hC : 0 ≤ C)
    (htr : ∀ E : Set Batch, MeasurableSet E →
      (iidLaw (densLaw f) n).real (draw n ⁻¹' E) ≤ C*(poissonSample (densLaw f) n).real E)
    (hb : ((n:ℝ)+1)^2 * (C*p) ≤ η)
    (hi : ∀ l u : ℝ, ∃ E : Set Batch, MeasurableSet E ∧
      (poissonSample (densLaw f) n).real E ≤ p ∧
      ∀ w ∉ E, 0 ≤ l → u ≤ 1 → t ≤ u-l → Q l u w) :
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∀ z ∉ bad, ∀ l ∈ latticeSites a (1/G), ∀ u ∈ latticeSites a (1/G),
        0 ≤ l → u ≤ 1 → t ≤ u-l → Q l u (draw n z) := by
  obtain ⟨y,hy⟩ := long_noise_grid hg hgn a
  choose E hme hp he using hi
  let bad := fun i : Fin (n+1) × Fin (n+1) => draw n ⁻¹' E (y i.1) (y i.2)
  refine ⟨⋃ i, bad i,MeasurableSet.iUnion (fun i => (hme _ _).preimage (measurable_draw n)),?_,?_⟩
  · have hle (i : Fin (n+1) × Fin (n+1)) : (iidLaw (densLaw f) n).real (bad i) ≤ C*p :=
      (htr _ (hme _ _)).trans (mul_le_mul_of_nonneg_left (hp _ _) hC)
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun i _ => hle i).trans ?_)
    simpa [Fintype.card_prod,sq] using hb
  intro z hz l hl u hu h0 h1 hw
  have hlu := sub_nonneg.mp (ht.le.trans hw)
  obtain ⟨i,rfl⟩ := hy l hl ⟨h0,hlu.trans h1⟩
  obtain ⟨j,rfl⟩ := hy u hu ⟨h0.trans hlu,h1⟩
  exact he _ _ _ (fun hmem => hz (mem_iUnion.mpr ⟨(i,j),hmem⟩)) h0 h1 hw

theorem long_noise_union {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {n : ℕ} {a G C p t v η : ℝ} (hg : 0 < G) (hgn : G ≤ n) (ht : 0 < t)
    (hC : 0 ≤ C)
    (htr : ∀ E : Set Batch, MeasurableSet E →
      (iidLaw (densLaw f) n).real (draw n ⁻¹' E) ≤ C*(poissonSample (densLaw f) n).real E)
    (hb : ((n:ℝ)+1)^2 * (C*p) ≤ η)
    (hi : ∀ l u : ℝ, ∃ E : Set Batch, MeasurableSet E ∧
      (poissonSample (densLaw f) n).real E ≤ p ∧
      ∀ w ∉ E, 0 ≤ l → u ≤ 1 → t ≤ u-l →
        |chordSlope (observedMass n w) l u-binMean f l u| ≤ v) :
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∀ z ∉ bad, ∀ l ∈ latticeSites a (1/G), ∀ u ∈ latticeSites a (1/G),
        0 ≤ l → u ≤ 1 → t ≤ u-l →
        |chordSlope (observedMass n (draw n z)) l u-binMean f l u| ≤ v := by
  exact long_grid_union
    (fun l u w => |chordSlope (observedMass n w) l u-binMean f l u| ≤ v)
    hg hgn ht hC htr hb hi

end OracleCount.GridCone
