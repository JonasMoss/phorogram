module
public import RegularSecond.Parity.Main
public import RegularSecond.Parity.RestScore

/-! # The even–odd separation for the empirical score

The same example separates the deterministic drift and, with probability
tending to one, the empirical score minus loss. The conclusion leaves
open whether the score actually selects a different minimizer. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

/-- Joint deterministic and sample versions of Proposition 3. The
example, subsequence and constant are common to both domains and all
deterministic choices of the kernel family. -/
theorem proposition_three_sample : ∃ f v : ℝ → ℝ,
    (∀ Ω ∈ lineDomains, LineH1 Ω f v ∧ HalfSmooth Ω v) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/2 → LogMoment f θ) ∧ ¬LogMoment f (1/2) ∧
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ c > (0:ℝ), ∀ Ω ∈ lineDomains,
    (∀ᶠ i in atTop, (∃ k, SplineKernel Ω (gap4 1 (u i)) k) ∧
      ∀ k, SplineKernel Ω (gap4 1 (u i)) k → Separated v (u i) c (drift f k (u i))) ∧
    ∀ k : ℕ → ℝ → ℝ → ℝ, (∀ n, 0 < n → SplineKernel Ω (gap4 1 n) (k n)) →
      Tendsto (fun i => sampleLaw f (u i) {X | ¬ Separated v (u i) c
        (fun m => lineCrit (k (u i)) m X - lossAt f m X)}) atTop (𝓝 0) := by
  obtain ⟨f, v, H, ht, hno, u, hu, c, hc, h⟩ := large_diagonal
  refine ⟨f, v, H, ht, hno, u, hu, c, hc, fun Ω hΩ => ?_⟩
  obtain ⟨U, P⟩ := exists_pair hΩ
  obtain ⟨hf, hs⟩ := H Ω hΩ
  have hsep := hu.tendsto_atTop.eventually (separation hΩ hf hc)
  constructor
  · filter_upwards [h Ω hΩ U P, hsep, hu.tendsto_atTop.eventually (remainder P hf hs one_pos one_pos)]
      with i ⟨hk, hd⟩ sep hr
    exact ⟨hk, fun k K => sep (term U f k (u i)) _ (hd k K) (hr k K)⟩
  intro k K
  obtain ⟨S, hS, hR⟩ := score_remainder P hf hs one_pos
  have hX := hR k K 1 one_pos
  unfold Likely at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX.comp hu.tendsto_atTop) (.of_forall fun _ => zero_le) ?_
  filter_upwards [h Ω hΩ U P, hsep, hu.tendsto_atTop.eventually hS, hu.tendsto_atTop.eventually_gt_atTop 0]
    with i ⟨_, hd⟩ sep hcard hi
  refine measure_mono fun X hbad hgood => ?_
  obtain ⟨a, ha⟩ := hgood
  exact hbad (sep (term U f (k (u i)) (u i)) _ (hd _ (K _ hi)) ⟨S _, a, hcard, ha⟩)

end OracleCount.RegularSecond.Parity
