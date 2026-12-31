module
public import GridCounts.LongBracket
public import GridCounts.LongOccupied
public import GridCounts.LongPath
public import GridCounts.LongSample
import Mathlib.Tactic

/-! # Simultaneous comparison of occupied bin counts

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The exceptional
set precedes the cover and target. The mean error is bounded under the
unconditional sample law, for each deterministic cover. Ties, including
ties between paths of different lengths, are allowed.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem sample_guarded_windows {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {M : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hM : 0 ≤ M) :
    ∃ C F : ℝ, 0 ≤ C ∧ 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ζ : ℝ}, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧
        ∀ {η : ℝ}, 0 < η → ∀ᶠ n in atTop, ∀ a : ℝ,
        ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
        ∀ {k m p : ℕ} {R : ℝ} (v : GuardedCover n k m p (T n) (G n) a δ ζ R f),
        ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
          (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤ v.cost K C F ∧
          ∀ z ∉ bad, ∀ q x j, LongPilot f q M ρ →
            BestPath (latticeSites a (1/G n)) (windowFee z (T n) (G n) q 0) x j →
            x 0 = 0 → x j = 1 → v.bracket z q (occupied z (pathBins x j)) (err z) := by
  obtain ⟨C,F,hC,hF,hw⟩ := guarded_comparison hf hp h hsmall hM
  refine ⟨C,F,hC,hF,?_⟩
  intro δ hδ hδ'
  obtain ⟨K,hK,hguard⟩ := hw hδ hδ'
  refine ⟨K,hK,?_⟩
  intro ζ hζ
  obtain ⟨ρ,hρ,hρζ,hρδ,hlong⟩ := sample_long_bins hf.continuousOn hp h hM hδ hζ
  refine ⟨ρ,hρ,hρζ,?_⟩
  intro η hη
  filter_upwards [hguard,hlong (half_pos hη),
    sample_grid_occupied hf.continuousOn hp h hsmall (half_pos hη),eventually_gt_atTop 0]
    with n hg hl ho hn
  intro a
  obtain ⟨B,hB,hb,hbins⟩ := hl a
  obtain ⟨E,hE,he,hocc⟩ := ho a
  let H := {z : Fin n → ℝ | ∀ i, z i ∉ latticeSites a (1/G n)}
  have hH : (iidLaw (densLaw f) n).real Hᶜ = 0 := by
    rw [measureReal_def,show iidLaw (densLaw f) n Hᶜ = 0 from
      ae_iff.mp (long_miss_ae n a (1/G n)),ENNReal.toReal_zero]
  refine ⟨(B ∪ E) ∪ Hᶜ,(hB.union hE).union (long_miss_meas _ _ _).compl,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hH,add_zero]
    exact (measureReal_union_le _ _).trans ((add_le_add hb he).trans_eq (add_halves η))
  intro k m p R v
  obtain ⟨err,hi,hm,herr⟩ := hg hζ (hρζ.trans (half_le_self hζ.le)) hρδ v
  refine ⟨err,hi,hm,?_⟩
  intro z hz q x j hq hx h₀ h₁
  have hzB : z ∉ B := fun h => hz (.inl (.inl h))
  have hzE : z ∉ E := fun h => hz (.inl (.inr h))
  have hzH : z ∈ H := by_contra fun h => hz (.inr h)
  rw [hx.long_occupied h₀ h₁ hn hzH (hocc z hzE)]
  exact herr z (hbins z hzB) q x j hq hx h₀ h₁

end OracleCount.GridCone
