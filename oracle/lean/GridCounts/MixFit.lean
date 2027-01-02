module
public import GridCounts.MixGridPath
public import GridCounts.MixLoss
public import GridCounts.MixComparison
import Mathlib.Tactic

/-! # All optimal histogram partitions on the integer grid

For oracle/notes/ratio-one-general.md, §3, Corollary 3. A zero-price
optimal path is equivalent to a best histogram partition, including
all ties. The only additional exceptional set has probability zero.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open SharpRisk

variable {n G k m p : ℕ} {T δ ζ R M ρ η E : ℝ} {f q : ℝ → ℝ}

theorem gridFit_iff_path {z : Fin n → ℝ} {B : Bins}
    (T : ℝ) (hg : 0 < G) (hmiss : ∀ i, z i ∉ latticeSites 0 (1/(G:ℝ)))
    (hq : ContinuousOn q (Icc 0 1)) :
    GridFit q z G B ↔ ∃ x j, x 0 = 0 ∧ x j = 1 ∧ pathBins x j = B ∧
      BestPath (latticeSites 0 (1/(G:ℝ))) (windowFee z T G q 0) x j := by
  constructor
  · rintro ⟨hb,hbest⟩
    obtain ⟨x,j,hl,hr,hm,hi,rfl⟩ := partition_lattice_path hg hb
    refine ⟨x,j,hl,hr,rfl,hm,hi,?_⟩
    intro y r hy₀ hy₁ hy hy'
    have hpart := lattice_path_partition hg (hy₀.trans hl) (hy₁.trans hr) hy hy'
    rw [← path_histLoss T hmiss hq hm hi hb,← path_histLoss T hmiss hq hy hy' hpart]
    exact hbest _ hpart
  · rintro ⟨x,j,hl,hr,rfl,hx⟩
    have hb := lattice_path_partition hg hl hr hx.mem hx.inc
    refine ⟨hb,?_⟩
    intro C hc
    obtain ⟨y,r,hy₀,hy₁,hy,hy',rfl⟩ := partition_lattice_path hg hc
    rw [path_histLoss T hmiss hq hx.mem hx.inc hb,path_histLoss T hmiss hq hy hy' hc]
    exact hx.best _ _ (hy₀.trans hl.symm) (hy₁.trans hr.symm) hy hy'

variable [IsProbabilityMeasure (densLaw f)]
  {v : GuardedCover n k m p T G 0 δ ζ R f}

theorem GuardedCover.Comparison.grid (h : v.Comparison M ρ η E)
    (hf : ContinuousOn f (Icc 0 1)) (hg : 0 < G) :
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
        (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤ E ∧
        ∀ z ∉ bad, ∀ q B, LongPilot f q M ρ → GridFit q z G B →
          v.bracket z q (occupied z B) (err z) := by
  obtain ⟨bad,hm,hprob,err,hi,he,hw⟩ := h
  let H := {z : Fin n → ℝ | ∀ i, z i ∉ latticeSites 0 (1/(G:ℝ))}
  have hnull : (iidLaw (densLaw f) n).real Hᶜ = 0 := by
    rw [measureReal_def,show iidLaw (densLaw f) n Hᶜ = 0 from
      ae_iff.mp (long_miss_ae n 0 _),ENNReal.toReal_zero]
  refine ⟨bad ∪ Hᶜ,hm.union (long_miss_meas _ _ _).compl,?_,err,hi,he,?_⟩
  · exact (measureReal_union_le _ _).trans (by rwa [hnull,add_zero])
  intro z hz q B hq hb
  have hmiss : z ∈ H := by_contra fun h => hz (.inr h)
  have hc : ContinuousOn q (Icc 0 1) := by simpa using hq.globalBound.cont.add hf
  obtain ⟨x,j,hl,hr,rfl,hx⟩ := (gridFit_iff_path T hg hmiss hc).mp hb
  exact hw z (fun h => hz (.inl h)) q x j hq hx hl hr

end OracleCount.GridCone
