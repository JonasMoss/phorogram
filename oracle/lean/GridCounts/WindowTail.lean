module
public import GridCounts.WindowRunGrid
import Mathlib.Tactic

/-! # The short-run tail in Lemma 2(i)

For oracle/notes/ratio-one-general.md, §3. On the complement of one
exceptional event, every run of d+1 consecutive bins of every eligible
sample minimizer needs total level greater than s. Bounding the actual
total level by the number of visited cells is a separate step.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open SampleChainGrid

/-- Here N is the number of grid spacings in the test interval, hence
N = λ S. Each level bounds both bins of its pair. The price, target,
path and starting index are all quantified after the exceptional set. -/
theorem sample_run_tail {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {G T : ℕ → ℝ} (hL : Tendsto (fun n => G n/T n) atTop atTop)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {m D E β₀ : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n in atTop,
      ∀ {a : ℝ} {N : ℕ}, SampleChainGrid f n N a (T n) (G n) m →
        (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 → BoundedSlope a (a+N/G n) E f →
        ∀ s d : ℕ, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
          (iidLaw (densLaw f) n).real bad ≤
            C * (N:ℝ)^2 * (√N * exp (log 16 * s - 2*d)) ∧
          ∀ z ∉ bad, ∀ {q : ℝ → ℝ} {β : ℝ} {x : ℕ → ℝ} {j i : ℕ},
            BoundedSlope a (a+N/G n) D q → |β| ≤ β₀ →
            BestPath (latticeSites a (1/G n))
              (histogramFee (observedMass n (draw n z)) q (samplePrice n (T n) (G n) β)) x j →
            i+d+1 ≤ j → a ≤ x i → x (i+d+1) ≤ a+N/G n →
            ∀ k : Fin d → ℕ, RunCutoff x i (T n) (G n) c k → s < ∑ l, k l := by
  obtain ⟨C,c,hC,hc,hc1,hr⟩ := ChainBins.iid_chains (densLaw f) hL hT hsmall hm
    (by positivity : 0 ≤ 2*D+E) β₀
  refine ⟨C,c,hC,hc,hc1,?_⟩
  filter_upwards [hr] with n hn
  intro a N h hp hf s d
  let g := h.bins
  refine ⟨draw n ⁻¹' g.runEvent c (2*D+E) (-β₀) s d,
    (measurable_draw n) (g.runEvent_meas _ _ _ _ _),?_,?_⟩
  · have he := hn g (β := -β₀) (by rw [abs_neg,abs_of_nonneg hβ])
      measurableSet_Ioc hp h.region_subset s d
    refine le_trans ?_ (he.trans ?_)
    · unfold ChainBins.runEvent
      rw [preimage_iUnion]
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [preimage_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    · rw [mul_div_cancel₀ _ (div_pos h.hG h.hT).ne',Nat.floor_natCast,sq]
      have hh := h.starts_le
      have hc' : 0 ≤ C := zero_le_one.trans hC
      gcongr
  · intro z hz q β x j i hq hβ' hx hi hl hu k hcut
    exact lt_of_not_ge fun hs => hz (h.detect hx hi hl hu hf hq hβ' k hs hcut)

end OracleCount.GridCone
