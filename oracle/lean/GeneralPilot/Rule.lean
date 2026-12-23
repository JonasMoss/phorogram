module

public import GeneralPilot.Compact

/-! # A measurable rule for fitting a histogram to a pilot

The partitions with knots on regular grids are countable. For a continuous pilot some
grid partition is within τ of the best fit, for every τ > 0. The rule takes the first one in a
fixed enumeration, so its choice is a measurable function of the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → ℝ} {τ : ℝ}

/-- The histogram of a fixed partition is jointly measurable in the sample and the point. -/
theorem histogram_joint (n : ℕ) (B : Bins) :
    Measurable (Function.uncurry fun (X : Fin n → ℝ) x => histogram X B x) := by
  unfold histogram Function.uncurry
  refine Finset.measurable_sum _ fun e _ => ?_
  have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => sampleHeight p.1 e.1 e.2 :=
    ((measurable_sampleMass n e.1 e.2).div_const _).comp measurable_fst
  have h2 : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ∈ Ico e.1 e.2} :=
    measurable_snd measurableSet_Ico
  exact h1.indicator h2

/-- The loss of a fixed partition for a pilot computed from the sample is measurable. -/
theorem measurable_histLoss (hg : Measurable (Function.uncurry g)) (B : Bins) :
    Measurable fun X => histLoss (g X) X B := by
  have h1 : (fun X => histLoss (g X) X B) =
      fun X => ∫ x, (histogram X B x - g X x) ^ 2 ∂unitVol :=
    funext fun X => sqDist_eq (histogram X B) (g X)
  rw [h1]
  have h2 : Measurable (Function.uncurry fun X x => (histogram X B x - g X x) ^ 2) :=
    ((histogram_joint n B).sub hg).pow_const 2
  exact h2.stronglyMeasurable.integral_prod_right.measurable

/-- The same for a fixed function that is continuous on [0,1]. -/
theorem measurable_histLoss_fixed (hf : ContinuousOn f (Icc 0 1)) (B : Bins) :
    Measurable fun X : Fin n → ℝ => histLoss f X B := by
  have hc : Continuous (ext f) := hf.comp_continuous (by fun_prop) clip_mem
  simp_rw [← histLoss_ext f]
  exact measurable_histLoss (g := fun _ => ext f) (hc.measurable.comp measurable_snd) B

theorem oracleLoss_lt_grid (hf : Continuous f) (X : Fin n → ℝ) {v : ℝ} (hv : oracleLoss f X < v) :
    ∃ i : GridCandidate, histLoss f X i.2.val < v := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt hv
  rw [C.2.histLoss_cont X hf] at hC
  obtain ⟨i, -, hi⟩ := C.2.approx_grid_of hf X hC
  exact ⟨i, by rwa [(mem_gridPartitions.mp i.2.property).histLoss_cont X hf]⟩

/-- For a pilot with continuous paths the oracle loss is measurable, as it is an infimum over
countably many grid partitions. -/
theorem measurable_oracleLoss_pilot (hg : Measurable (Function.uncurry g))
    (hc : ∀ X, Continuous (g X)) : Measurable fun X => oracleLoss (g X) X := by
  refine measurable_of_Iio fun v => ?_
  have h : (fun X => oracleLoss (g X) X) ⁻¹' Iio v =
      ⋃ i : GridCandidate, {X | histLoss (g X) X i.2.val < v} := by
    ext X
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    exact ⟨oracleLoss_lt_grid (hc X) X, fun ⟨i, hi⟩ =>
      (oracleLoss_le _ X (mem_gridPartitions.mp i.2.property).free).trans_lt hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_lt (measurable_histLoss hg _) measurable_const

/-- A selection with countably many values and measurable level sets. -/
structure CountableRule (B : (Fin n → ℝ) → Bins) : Prop where
  countable : (range B).Countable
  level : ∀ b, MeasurableSet {X | B X = b}

/-- Any statistic that is measurable for each fixed partition stays measurable at the rule. -/
theorem CountableRule.measurable_comp {B : (Fin n → ℝ) → Bins} (h : CountableRule B)
    {β : Type*} [MeasurableSpace β] {φ : (Fin n → ℝ) → Bins → β}
    (hφ : ∀ b, Measurable fun X => φ X b) : Measurable fun X => φ X (B X) := by
  intro s hs
  have e : (fun X => φ X (B X)) ⁻¹' s =
      ⋃ b ∈ range B, {X | B X = b} ∩ (fun X => φ X b) ⁻¹' s := by
    ext X
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun hX => ⟨B X, ⟨X, rfl⟩, rfl, hX⟩, fun ⟨b, _, hb, hX⟩ => by rwa [hb]⟩
  rw [e]
  exact MeasurableSet.biUnion h.countable fun b _ => (h.level b).inter (hφ b hs)

/-- **A measurable rule exists.** For a jointly measurable pilot with continuous paths and any
tolerance τ > 0 there is a near fit for every sample, chosen among countably many partitions with
measurable level sets. Its loss for f and its number of occupied bins are measurable. -/
theorem exists_rule (hg : L2Pilot g) (hc : ∀ X, Continuous (g X)) (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, PilotNear (g X) X (B X) τ) ∧ CountableRule B ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → Measurable fun X => histLoss f X (B X)) ∧
      (∀ f : ℝ → ℝ, H1Density f → Measurable fun X => histLoss f X (B X)) ∧
      Measurable fun X => (occupied X (B X) : ℝ) := by
  classical
  have : Nonempty GridCandidate :=
    ⟨⟨1, {(0,1)}, mem_gridPartitions.mpr (unit_partition (by decide))⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat GridCandidate
  have hex (X : Fin n → ℝ) :
      ∃ k, histLoss (g X) X (u k).2.val < oracleLoss (g X) X + τ := by
    obtain ⟨i, hi⟩ := oracleLoss_lt_grid (hc X) X (lt_add_of_pos_right _ hτ)
    obtain ⟨k, rfl⟩ := hu i
    exact ⟨k, hi⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (measurable_histLoss hg.meas _)
      ((measurable_oracleLoss_pilot hg.meas hc).add_const τ)
  let B (X : Fin n → ℝ) : Bins := (u (Nat.find (hex X))).2.val
  have hR : CountableRule B := by
    refine ⟨(countable_range fun k => (u k).2.val).mono ?_, fun b => ?_⟩
    · rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
    · exact hN (MeasurableSet.of_discrete (s := {k | (u k).2.val = b}))
  have hf (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1)) : Measurable fun X => histLoss f X (B X) :=
    hR.measurable_comp (measurable_histLoss_fixed h)
  refine ⟨B, fun X => ⟨(mem_gridPartitions.mp (u _).2.property).free, fun C hC => ?_⟩, hR, hf,
    fun f h => hf f ?_, hR.measurable_comp (φ := fun X b => (occupied X b : ℝ))
      (measurable_occupied n)⟩
  · exact (Nat.find_spec (hex X)).le.trans (add_le_add (oracleLoss_le _ X hC) le_rfl)
  · have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this

end OracleCount.GeneralPilot
