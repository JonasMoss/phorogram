module

public import SquareRisk.Lower.Main

/-! # Densities without a bound: the assembly

`squareBest_of`: the best bins after the data have the limit `roughLimit f` if the roughness of f²
does not gather. `squareRule_of`: one rule has this limit for all densities with a finite roughness
of f² of some order p > 2/3. Both take the other parts of the proof as hypotheses.
`BDens.square`: the class contains the bounded densities of `RoughRisk`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ}

/-- **The best bins.** -/
theorem squareBest_of (hS : SquareSlope) (hB : SquareBlock) (hU : SquareUpper) (h : QDens f)
    (hA : NoGather (sq f)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) := by
  obtain ⟨h1, h2⟩ := hS f h hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hU f h hA h1 h2 _ (half_pos hε),
    squareLower_of hB f h h1 _ (half_pos hε)] with n h4 h5
  change _ ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n at h5
  change (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ≤ _ at h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem QDens.memLp (h : QDens f) : MemLp f 2 unitVol :=
  h.four.mono_exponent (by norm_num)

theorem QDens.prob (h : QDens f) : IsProbabilityMeasure (densLaw f) := by
  rw [← Lower.cut_law f]; exact (Lower.cut_dens h).prob

theorem QDens.oracle_integrable (h : QDens f) (n : ℕ) :
    Integrable (oracleLoss f) (GeneralPilot.sampleLaw f n) := by
  have h1 := Lower.oracle_integrable (Lower.cut_dens h) n
  rwa [Lower.cut_loss, Lower.cut_law] at h1

/-- Near fits to a good estimate have the limit of the best bins. -/
theorem near_square (h : QDens f) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hR : ∀ n, CountableRule (B n))
    (hB : ∀ n X, PilotNear (q n X) X (B n X) (τ n)) {ℓ : ℝ}
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n)
      atTop (𝓝 ℓ)) : HasLimit f B ℓ := by
  have := h.prob
  have hP : ∀ n, IsProbabilityMeasure (GeneralPilot.sampleLaw f n) := fun n => by
    change IsProbabilityMeasure (iidLaw (densLaw f) n); infer_instance
  refine excess_limit (fun n X => histLoss_nonneg _ _ _)
    (fun n => (hR n).measurable_comp (measurable_histLoss_memLp h.memLp))
    (fun n _ => h.oracle_integrable n) hq.int hq.lim hτ
    (fun n => ae_of_all _ fun X => ⟨oracleLoss_le f X (hB n X).1, fun η hη => ?_⟩) hℓ
  have h1 := (hB n X).excess (h0 n) h.memLp ((hq.l2 n).memLp X) hη
  have h2 : 0 ≤ (2 / η + 4) * τ n := mul_nonneg (by positivity) (h0 n)
  linarith

/-- **One rule**, for all densities with a finite roughness of f² of some order p > 2/3. The rule
knows neither p nor the roughness V. -/
def SquareRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
  (∀ n, CountableRule (B n)) ∧ (∀ n X, FreePartition (B n X)) ∧
  ∀ f p V, QDens f → 2/3 < p → RoughLE (sq f) p V →
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 (roughLimit f))

theorem squareRule_of (hS : SquareSlope) (hC : SquareCheap) (hP : SquarePilot) (hB : SquareBlock)
    (hU : SquareUpper) : SquareRule := by
  obtain ⟨q, hq, hr⟩ := hP
  choose B hR hN using fun n => exists_near_rule (hq n) (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, hR, fun n X => (hN n X).1, fun f p V h hp hV => ?_⟩
  exact near_square h (hr f h (hC f p V h hp hV)) (fun n => by positivity) tol_lim hR hN
    (squareBest_of hS hB hU h (hV.graded hp).noGather)

end OracleCount.SquareRisk
