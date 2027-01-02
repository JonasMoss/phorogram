module
public import GridCounts.VisitGaps
public import GridCounts.VisitWindow
import Mathlib.Tactic

/-! # Window comparison with an explicit charge for gaps

For oracle/notes/ratio-one-general.md, §3, Corollary 3.
For a finite cover of the complement, the mean bound involves just
the window size, the total length of the gaps and their number.
This uses the general slope bound of Lemma 2(i) on each gap.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem sample_windows_cover {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {D β₀ δ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hδ : 0 < δ) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hD : 0 ≤ D) (hβ : 0 ≤ β₀) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {k m : ℕ} {a R : ℝ}
      (W : Fin k → SampleWindow n (T n) (G n) a δ R f) (L U : Fin m → ℝ),
      0 < R → (∀ i j, i < j → (W i).U ≤ (W j).L) →
      (∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1) →
      Icc 0 1 \ (⋃ i, Icc (W i).L (W i).U) ⊆ ⋃ i, Icc (L i) (U i) →
      ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
        (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤
          K/(2*R) * (T n * (G n/T n)^((1:ℝ)/5)) +
            (∑ i, (1 + T n*(U i-L i)))*(C*(G n/T n)^((1:ℝ)/5)) ∧
        ∀ z q β x j, BestPath (latticeSites a (1/G n)) (windowFee z (T n) (G n) q β) x j →
          x '' Iic j ⊆ Icc 0 1 → |β| ≤ β₀ → (∀ i, BoundedSlope (L i) (U i) D q) →
          (∀ i, let v := W i
            WindowFit z (T n) (G n) β₀ a v.A v.B v.L v.U v.σ q β x j) →
          (∑ i, (↑(sInf ((W i).counts z q β)) : ℝ)) - err z ≤ j ∧
            (j : ℝ) ≤ (∑ i, (↑(sSup ((W i).counts z q β)) : ℝ)) + err z := by
  obtain ⟨K,hK,hw⟩ := sample_windows hf hp hδ h hsmall hβ
  obtain ⟨C,hC,hg⟩ := sample_gap_count hf hp h hsmall hD hβ
  refine ⟨K,C,hK,hC,?_⟩
  filter_upwards [hw,hg] with n hw hg
  intro k m a R W L U hR hsep hl hc
  obtain ⟨b,hb,hi,hm,hgap⟩ := hg (a := a) L U hl
  obtain ⟨err,he,hei,hem⟩ := hw W b hR hsep hb hi hm
  refine ⟨err,hei,hem,?_⟩
  intro z q β x j hx hsub hprice hs hfit
  refine he z q β x j hx hfit (hgap z x j _ sdiff_subset ?_ ?_)
  · exact fun y hy => hc ⟨hsub hy.1,hy.2⟩
  · exact fun i => ⟨q,β,hs i,hprice,hx⟩

end OracleCount.GridCone
