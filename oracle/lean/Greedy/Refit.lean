import GeneralPilot.Excess

/-!
# Refitting over a restricted pool

A random pool may be constructed using the same sample as the pilot. It suffices
that a member P of the pool has the leading risk of the free oracle. A fit H
beating P for the pilot inherits this risk and has negligible expected excess.
-/

open MeasureTheory Filter OracleCount OracleCount.GeneralPilot
open scoped Topology
noncomputable section
namespace GreedyRefit

/-- Pointwise loss comparison with any single candidate in the pool. -/
theorem pilot_loss_le {f q P H : ℝ → ℝ} (hf : MemLp f 2 unitVol) (hq : MemLp q 2 unitVol)
    (hp : MemLp P 2 unitVol) (hh : MemLp H 2 unitVol) (hcmp : sqDist H q ≤ sqDist P q)
    {η : ℝ} (hη : 0 < η) :
    sqDist H f ≤ (1 + 2 * η) * sqDist P f + (2 / η + 4) * sqDist q f := by
  have h1 := sqrt_sqDist_tri hh hq hf
  have h2 := sqrt_sqDist_tri hp hf hq
  rw [sqDist_comm f q] at h2
  have h3 : √(sqDist H f) ≤ √(sqDist P f) + 2 * √(sqDist q f) := by
    linarith [Real.sqrt_le_sqrt hcmp]
  have h4 := gap_le (sqDist_nonneg H f) (sqDist_nonneg P f) (sqDist_nonneg q f) hη h3
  linarith

/-- Restricted refitting preserves the leading risk constant and gives
o(n^{-2/3}) expected excess risk over the free oracle. The comparator P
may depend on the true density. -/
theorem pilot_transfer {f : ℝ → ℝ} {q P H : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {C : ℝ}
    (h : H1Density f) (hq : PilotRisk f q)
    (hp : ∀ᶠ n in atTop, Integrable (fun X => sqDist (P n X) f) (sampleLaw f n))
    (hcmp : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      MemLp (P n X) 2 unitVol ∧ MemLp (H n X) 2 unitVol ∧
      sqDist (H n X) (q n X) ≤ sqDist (P n X) (q n X) ∧
      oracleLoss f X ≤ sqDist (H n X) f)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => sqDist (H n X) f) (sampleLaw f n))
    (hfree : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n)
      atTop (𝓝 C))
    (hP : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (P n X) f ∂sampleLaw f n)
      atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (H n X) f ∂sampleLaw f n)
      atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (sqDist (H n X) f - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨_, _, ho⟩ := oracle_risk h
  have hu {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      sqDist (H n X) f ≤ (1 + 2 * η) * sqDist (P n X) f + (2 / η + 4) * sqDist (q n X) f := by
    filter_upwards [hcmp] with n hc
    filter_upwards [hc] with X hX
    exact pilot_loss_le (h1_memLp h) ((hq.l2 n).memLp X) hX.1 hX.2.1 hX.2.2.1 hη
  have hi : ∀ᶠ n in atTop, Integrable (fun X => sqDist (H n X) f) (sampleLaw f n) := by
    filter_upwards [hm, hp, hq.int, hu one_pos] with n hm' ip iq h1
    refine ((ip.const_mul (1 + 2 * 1)).add (iq.const_mul (2 / 1 + 4))).mono' hm' ?_
    filter_upwards [h1] with X hX
    rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
    exact hX
  have hH : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (H n X) f ∂sampleLaw f n)
      atTop (𝓝 C) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hfree.eventually_const_lt ha, hi, hcmp, eventually_ge_atTop 1]
        with n h1 ih hc hn
      exact h1.trans_le (mul_le_mul_of_nonneg_left (integral_mono_ae (ho n hn).1 ih
        (hc.mono fun _ hX => hX.2.2.2)) (by positivity))
    · have hc : Tendsto (fun η : ℝ => (1 + 2 * η) * C) (𝓝[>] 0) (𝓝 C) := by
        have : Tendsto (fun η : ℝ => (1 + 2 * η) * C) (𝓝 0) (𝓝 ((1 + 2 * 0) * C)) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨η, he, hη⟩ := ((hc.eventually_lt_const ha).and self_mem_nhdsWithin).exists
      have hη0 : 0 < η := hη
      have hlim := (hP.const_mul (1 + 2 * η)).add (hq.lim.const_mul (2 / η + 4))
      simp only [mul_zero, add_zero] at hlim
      filter_upwards [hlim.eventually_lt_const he, hi, hp, hq.int, hu hη0]
        with n h1 ih ip iq h2
      have h3 := integral_mono_ae ih
        ((ip.const_mul (1 + 2 * η)).add (iq.const_mul (2 / η + 4))) h2
      rw [integral_add' (ip.const_mul _) (iq.const_mul _), integral_const_mul,
        integral_const_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      refine lt_of_le_of_lt (h4.trans_eq ?_) h1
      ring
  refine ⟨hH, ?_⟩
  have hdiff := hH.sub hfree
  rw [sub_self] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hi, eventually_ge_atTop 1] with n ih hn
  rw [integral_sub ih (ho n hn).1, mul_sub]

end GreedyRefit
