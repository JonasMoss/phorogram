module
public import GridCounts.LongCover
import Mathlib.Tactic

/-! # From the long-bin estimate to the count comparison

For oracle/notes/ratio-one-general.md, §3, Corollary 3.
All slope and fit conditions on individual windows follow from the
deterministic cover, the pilot error and the single long-bin event.
The mean is taken on the original sample space.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem guarded_comparison {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {M : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hM : 0 ≤ M) :
    ∃ C F : ℝ, 0 ≤ C ∧ 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ {k m p : ℕ} {a R ζ ρ : ℝ},
        0 < ζ → ρ ≤ ζ → ρ ≤ δ/(2*10^27) →
        ∀ v : GuardedCover n k m p (T n) (G n) a δ ζ R f,
        ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
          (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤ v.cost K C F ∧
          ∀ z, NoLongBins a (1/G n) (log (n:ℝ)/T n) δ ζ M ρ (observedMass n (draw n z)) f →
            ∀ q x j, LongPilot f q M ρ →
              BestPath (latticeSites a (1/G n)) (windowFee z (T n) (G n) q 0) x j →
              x 0 = 0 → x j = 1 → v.bracket z q j (err z) := by
  obtain ⟨D,hd⟩ := visit_density_slope hf
  obtain ⟨C,F,hC,hF,hw⟩ := sample_windows_flat hf hp h hsmall (add_nonneg hd.nonneg hM)
  refine ⟨C,F,hC,hF,?_⟩
  intro δ hδ hδ'
  obtain ⟨K,hK,hc⟩ := hw hδ hδ'
  refine ⟨K,hK,?_⟩
  filter_upwards [hc] with n hn
  intro k m p a R ζ ρ hζ hr hr' v
  obtain ⟨err,hi,hm,he⟩ := hn v.W v.L v.U v.A v.B v.radius v.ordered v.short v.separated
    (v.density_flat hδ hζ) v.cover
  refine ⟨err,hi,hm,?_⟩
  intro z hz q x j hq hx hl hu
  refine he z q x j hx ?_ ?_ (v.pilot_flat hq hr (by linarith only [hr',hδ])) ?_
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨hl ▸ hx.ordered (Nat.zero_le i) hi,hu ▸ hx.ordered hi le_rfl⟩
  · exact fun i => (hq.global_slope hd).restrict (v.short i).1 (v.short i).2.2
  · exact fun i => hz.window_fit hq (v.guard i) hr hr' hx hl hu

end OracleCount.GridCone
