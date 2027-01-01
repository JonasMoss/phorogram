module

public import RoughRisk.Pilot.Main
public import RoughRisk.Lower.Main
public import RoughRisk.Block.Upper
public import JumpRisk.Oracle.Main

/-! # One histogram rule for densities rougher than bounded variation

`bestBins_of`: the best bins after the data have the limit `roughLimit f` under condition (A).
`rule_of`: one rule has this limit under condition (D), and it is also the rule for all densities of
bounded variation. Both take `SlopeExists` as a hypothesis, see `RoughRisk/Slope`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M : ℝ}

/-- **The best bins under condition (A).** -/
theorem bestBins_of (hS : SlopeExists) (h : BDens f M) (hA : NoGather f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) := by
  obtain ⟨h1, h2, h3⟩ := hS f M h hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [roughUpper f M h hA h1 h2 h3 _ (half_pos hε),
    roughLower_of blockLimit f M h h1 h2 h3 _ (half_pos hε)] with n h4 h5
  change _ ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n at h5
  change (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ≤ _ at h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A rule has the limit ℓ for the density f. -/
def HasLimit (f : ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins) (ℓ : ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 ℓ)

/-- **One rule for both classes.** -/
def RoughRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, CountableRule (B n)) ∧
  (∀ n X, FreePartition (B n X)) ∧ (∀ f, BVDensity f → HasLimit f B (limitRisk f)) ∧
    ∀ f M, BDens f M → Graded f → HasLimit f B (roughLimit f)

/-- Near fits to a good estimate have the limit of the best bins. -/
theorem near_rough (h : BDens f M) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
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
    (fun n _ => oracle_integrable h n) hq.int hq.lim hτ
    (fun n => ae_of_all _ fun X => ⟨oracleLoss_le f X (hB n X).1, fun η hη => ?_⟩) hℓ
  have h1 := (hB n X).excess (h0 n) h.memLp ((hq.l2 n).memLp X) hη
  have h2 : 0 ≤ (2 / η + 4) * τ n := mul_nonneg (by positivity) (h0 n)
  linarith

/-- Condition (D) gives condition (A). -/
theorem Graded.noGather' (h : Graded f) : NoGather f := by
  obtain ⟨a, ha, H⟩ := h
  intro ε hε
  obtain ⟨i, hi⟩ := (ha.tendsto_atTop_zero.eventually (ge_mem_nhds hε)).exists
  exact ⟨(1/2)^i, by positivity, fun S hS hl => (H i S hS hl).trans hi⟩

theorem rule_of (hS : SlopeExists) : RoughRule := by
  obtain ⟨q, hb, hr⟩ := roughPilot
  choose B hR hB using fun n => exists_near_rule ((hb _ uniform_bv).l2 n)
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, hR, fun n X => (hB n X).1, fun f h => ?_, fun f M h hD => ?_⟩
  · exact near_sharp h (hb f h) (fun n => by positivity) tol_lim hR hB (oracleLimit f h)
  · have hA := hD.noGather'
    exact near_rough h (hr f M h hD (hS f M h hA).1) (fun n => by positivity) tol_lim hR hB
      (bestBins_of hS h hA)

end OracleCount.RoughRisk
