import Greedy.Fitted

/-!
# Half-open empirical histograms

For partitions in the convention of OracleCount, the one-bin competitor
gives integrability and the unrestricted oracle gives both lower bounds.
A realization using limiting allocations can instead use sharp_fitted.
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
  GreedyGeometry GreedyAffine GreedyEmpirical GreedyBridge
open scoped Topology
noncomputable section
namespace GreedyMany

abbrev Partitions := ∀ n : ℕ, Sample n → Bins

def fittedLoss (f : ℝ → ℝ) (P : Partitions) : Loss := fun n X => histLoss f X (P n X)

theorem admissible_of_one_bin {f : ℝ → ℝ} (hf : H1Density f) {P : Partitions}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fittedLoss f P n) (sampleLaw f n))
    (hc : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, FreePartition (P n X) ∧
      histLoss f X (P n X) ≤ histLoss f X {(0,1)}) :
    Admissible f (fittedLoss f P) := by
  refine ⟨?_,hc.mono (fun _ h => h.mono fun X hX => oracleLoss_le f X hX.1)⟩
  filter_upwards [eventually_gt_atTop 0,hm,hc] with n hn h1 h2
  have h := integrable_binLossOf hf.dens hn le_rfl zero_lt_one le_rfl
  rw [hf.law_ext] at h
  refine h.mono' h1 ?_
  filter_upwards [h2] with X hX
  rw [fittedLoss,Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
  refine hX.2.trans_eq ?_
  rw [← histLoss_ext f X,(unit_partition (show 0 < (1:ℕ) by decide)).histLoss_cont X hf.dens.cont]
  simp [lossOf]

/-- Concrete form of the risk statement for measurable half-open outputs
of the two restricted optimizations. P is the comparison partition and
H is the partition returned by fitting to the clipped affine pilot. -/
theorem sharp_histogram {b : ℝ} {F : Trees} {js : ℕ → List ℕ} {P H : Partitions}
    (hb : 0 < b) (hb' : b ≤ 2) (hs : Small js) (hd : Diverse js)
    (h1 : ∀ᶠ n in atTop, 1 ∈ js n) (ht : Fitted b js F)
    (hg : Representation b F (fittedLoss (line b) P) (grid b))
    (hp : ∀ᶠ n in atTop, AEStronglyMeasurable (fittedLoss (line b) P n) (sampleLaw (line b) n))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fittedLoss (line b) H n) (sampleLaw (line b) n))
    (hc : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      FreePartition (P n X) ∧ histLoss (line b) X (P n X) ≤ histLoss (line b) X {(0,1)})
    (ho : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      FreePartition (H n X) ∧ histLoss (clippedPilot n X) X (H n X) ≤
        histLoss (clippedPilot n X) X (P n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss (line b) X (H n X)
      ∂sampleLaw (line b) n) atTop (𝓝 (coefficient b)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss (line b) X (H n X) -
      oracleLoss (line b) X ∂sampleLaw (line b) n) atTop (𝓝 0) := by
  refine sharp_fitted (P := fun n X => histogram X (P n X))
    (H := fun n X => histogram X (H n X)) hb hb' hs hd h1 ht hg
    (admissible_of_one_bin (GreedyAffine.density hb.le hb') hp hc) ?_ hm
  exact ho.mono fun _ h => h.mono fun X hX =>
    ⟨histogram_memLp X _,histogram_memLp X _,hX.2,oracleLoss_le _ X hX.1⟩

end GreedyMany
