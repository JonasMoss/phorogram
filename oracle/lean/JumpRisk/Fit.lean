module

public import JumpRisk.Measurable

/-! # One histogram rule for all densities of bounded variation

`exists_near_rule`: a measurable choice of a near fit to an estimate in L²(0,1].
`excess_limit`: the limit argument, for any two losses on samples.
`near_sharp`: near fits to an estimate with risk o(n^{-2/3}) have the limit of the oracle risk.
`oneRule_of`: the two statements `OracleLimit` and `OnePilot` give `OneRule`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule

/-- **A measurable rule exists.** The rule takes the first near fit in a fixed enumeration of the
grid partitions. The estimate is jointly measurable and need not have continuous paths. -/
theorem exists_near_rule {n : ℕ} {q : (Fin n → ℝ) → ℝ → ℝ} (hq : L2Pilot q) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, PilotNear (q X) X (B X) τ := by
  classical
  have : Nonempty GridCandidate :=
    ⟨⟨1, {(0,1)}, mem_gridPartitions.mpr (unit_partition (by decide))⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat GridCandidate
  have hex (X : Fin n → ℝ) : ∃ k, histLoss (q X) X (u k).2.val < oracleLoss (q X) X + τ := by
    obtain ⟨i, hi⟩ := oracleLoss_lt_grid_l2 (hq.memLp X) X (lt_add_of_pos_right _ hτ)
    obtain ⟨k, rfl⟩ := hu i
    exact ⟨k, hi⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (measurable_histLoss hq.meas _) ((measurable_oracleLoss_l2 hq).add_const τ)
  refine ⟨fun X => (u (Nat.find (hex X))).2.val, ⟨?_, fun b => ?_⟩, fun X =>
    ⟨(mem_gridPartitions.mp (u _).2.property).free, fun C hC => ?_⟩⟩
  · refine (countable_range fun k => (u k).2.val).mono ?_
    rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).2.val = b}))
  · exact (Nat.find_spec (hex X)).le.trans (add_le_add (oracleLoss_le _ X hC) le_rfl)

/-- **The limit argument.** A loss L that is above o, and close to it up to a factor and a distance
with mean o(n^{-2/3}), has the limit of o. -/
theorem excess_limit {P : ∀ n : ℕ, Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {o L d : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {τ : ℕ → ℝ} {ℓ : ℝ} (h0 : ∀ n X, 0 ≤ L n X)
    (hL : ∀ n, Measurable (L n)) (ho : ∀ n, 1 ≤ n → Integrable (o n) (P n))
    (hd : ∀ᶠ n in atTop, Integrable (d n) (P n))
    (hd0 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, d n X ∂P n) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂P n, o n X ≤ L n X ∧
      ∀ η, 0 < η → L n X - o n X ≤ 2 * η * o n X + (2 / η + 4) * (2 * d n X + τ n))
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, o n X ∂P n) atTop (𝓝 ℓ)) :
    (∀ᶠ n in atTop, Integrable (L n) (P n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂P n) atTop (𝓝 ℓ) := by
  have up {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, Integrable (L n) (P n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂P n ≤ (1 + 2 * η) * ((n:ℝ)^(2/3:ℝ) * ∫ X, o n X ∂P n) +
        (2 / η + 4) * (2 * ((n:ℝ)^(2/3:ℝ) * ∫ X, d n X ∂P n) + (n:ℝ)^(2/3:ℝ) * τ n) := by
    filter_upwards [hd, eventually_ge_atTop 1] with n hi hn
    have h1 : Integrable (fun X => 2 * d n X + τ n) (P n) :=
      (hi.const_mul 2).add (integrable_const _)
    have h2 := ((ho n hn).const_mul (1 + 2 * η)).add (h1.const_mul (2 / η + 4))
    have h3 : ∀ᵐ X ∂P n, L n X ≤ (1 + 2 * η) * o n X + (2 / η + 4) * (2 * d n X + τ n) :=
      (hB n).mono fun X hX => by linarith [hX.2 η hη]
    have h4 : Integrable (L n) (P n) := h2.mono' (hL n).aestronglyMeasurable
      (h3.mono fun X hX => by rwa [Real.norm_of_nonneg (h0 n X)])
    refine ⟨h4, (mul_le_mul_of_nonneg_left (integral_mono_ae h4 h2 h3)
      (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add ((ho n hn).const_mul _) (h1.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (hi.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  refine ⟨(up one_pos).mono fun n hn => hn.1, tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · filter_upwards [hℓ.eventually_const_lt ha, up one_pos, eventually_ge_atTop 1] with n h1 h2 hn
    exact h1.trans_le (mul_le_mul_of_nonneg_left
      (integral_mono_ae (ho n hn) h2.1 ((hB n).mono fun X hX => hX.1)) (by positivity))
  · have hc : Tendsto (fun η : ℝ => (1 + 2 * η) * ℓ) (𝓝[>] 0) (𝓝 ℓ) :=
      ((by fun_prop : Continuous fun η : ℝ => (1 + 2 * η) * ℓ).tendsto' 0 ℓ (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨η, h1, hη⟩ := ((hc.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    have h2 := (hℓ.const_mul (1 + 2 * η)).add
      (((hd0.const_mul 2).add hτ).const_mul (2 / η + 4))
    simp only [mul_zero, add_zero] at h2
    filter_upwards [up hη, h2.eventually_lt_const h1] with n h3 h4
    exact h3.2.trans_lt h4

variable {f : ℝ → ℝ} {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {τ : ℕ → ℝ}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- **Near fits to a good estimate have the oracle's limit.** The estimate may use the same
sample as the histogram. -/
theorem near_sharp (h : BVDensity f) (hq : PilotRisk f q) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hR : ∀ n, CountableRule (B n)) (hB : ∀ n X, PilotNear (q n X) X (B n X) (τ n)) {ℓ : ℝ}
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n)
      atTop (𝓝 ℓ)) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n)
        atTop (𝓝 ℓ) := by
  have := h.sampleLaw_prob
  refine excess_limit (fun n X => histLoss_nonneg _ _ _)
    (fun n => (hR n).measurable_comp (measurable_histLoss_memLp h.memLp))
    (fun n _ => h.integrable_oracleLoss n) hq.int hq.lim hτ
    (fun n => ae_of_all _ fun X => ⟨oracleLoss_le f X (hB n X).1, fun η hη => ?_⟩) hℓ
  have h1 := (hB n X).excess (h0 n) h.memLp ((hq.l2 n).memLp X) hη
  have h2 : 0 ≤ (2 / η + 4) * τ n := mul_nonneg (by positivity) (h0 n)
  linarith

/-- The uniform density. -/
theorem uniform_bv : BVDensity fun _ => 1 where
  bv := by
    rw [BoundedVariationOn, eVariationOn.constant_on
      ((subsingleton_singleton (a := (1:ℝ))).anti (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  nonneg _ _ := zero_le_one
  mass := by simp

/-- The tolerance 1/(n+1) is small enough. -/
theorem tol_lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have h2 : (n:ℝ)^(-(1/3):ℝ) * n = (n:ℝ)^(2/3:ℝ) := by
    rw [← Real.rpow_add_one hn.ne']; norm_num
  rw [mul_add, h2]
  linarith [Real.rpow_nonneg hn.le (-(1/3))]

/-- **One rule for all densities of bounded variation.** -/
theorem oneRule_of (h1 : OracleLimit) (h2 : OnePilot) : OneRule := by
  obtain ⟨q, hq⟩ := h2
  choose B hR hB using fun n => exists_near_rule ((hq _ uniform_bv).l2 n)
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  exact ⟨B, hR, fun n X => (hB n X).1, fun f h =>
    near_sharp h (hq f h) (fun n => by positivity) tol_lim hR hB (h1 f h)⟩

end OracleCount.JumpRisk
