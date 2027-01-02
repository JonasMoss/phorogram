module
public import GridCounts.MixCover
public import GridCounts.MixRate
import Mathlib.Tactic

/-! # Occupied counts on a constructed cover

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Both the
cover and the exceptional event precede the choice of target and
of a minimizing path. The coefficient F does not depend on δ.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

/-- One error with an unconditional mean bound and one exceptional
set for every eligible target and every tie on the whole interval. -/
def GuardedCover.Comparison {n k m p : ℕ} {T G a δ ζ R : ℝ}
    {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (v : GuardedCover n k m p T G a δ ζ R f) (M ρ η E : ℝ) : Prop :=
  ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
    ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
      (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤ E ∧
      ∀ z ∉ bad, ∀ q x j, LongPilot f q M ρ →
        BestPath (latticeSites a (1/G)) (windowFee z T G q 0) x j →
        x 0 = 0 → x j = 1 → v.bracket z q (occupied z (pathBins x j)) (err z)

theorem sample_mixed_windows {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {M : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hM : 0 ≤ M) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (K : ℝ), 0 < N ∧ 0 ≤ K ∧ ∀ {ζ : ℝ}, 0 < ζ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧ ∀ {R η : ℝ}, 0 < R → 0 < η →
          ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/T n ≤ d ∧ d ≤ 2*R/T n+1/G n ∧
            ∀ a, ∃ k m p, ∃ v : GuardedCover n k m p (T n) (G n) a δ ζ R f,
              v.Tiled N d ∧ v.Comparison M ρ η
                ((K/R + K*ζ + F*δ^((8:ℝ)/15)) * (T n*(G n/T n)^((1:ℝ)/5))) := by
  choose! N hN hc using fun δ (hd : 0 < δ) => sample_mixed_cover hf h hd
  obtain ⟨F,hF,hrate⟩ := sample_guarded_rate hf hp h hsmall hM N
  refine ⟨F,hF,?_⟩
  intro δ hd hd'
  obtain ⟨K,hK,hk⟩ := hrate hd hd'
  refine ⟨N δ,K,hN δ hd,hK,?_⟩
  intro ζ hz
  obtain ⟨ρ,hρ,hρζ,hb⟩ := hk hz
  refine ⟨ρ,hρ,hρζ,?_⟩
  intro R η hR hη
  filter_upwards [hc δ hd hz hR,hb hη] with n hn he
  obtain ⟨d,hl,hu,hv⟩ := hn
  refine ⟨d,hl,hu,?_⟩
  intro a
  obtain ⟨k,m,p,v,hw⟩ := hv a
  obtain ⟨bad,hm,hprob,herr⟩ := he a
  exact ⟨k,m,p,v,hw,bad,hm,hprob,herr v hw.charge⟩

end OracleCount.GridCone
