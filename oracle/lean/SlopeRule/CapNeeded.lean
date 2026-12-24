module

public import SlopeRule.Path

/-! # Some bound on the bins is needed

The density is 2x. The slope is 0 on [0, η] and right elsewhere. Its squared error is 4η, which tends
to zero with η. But every partition that nearly minimizes the criterion, with no bound on the bins,
has loss at least η³/48 - τ, on every sample (`flat_loss`). With η = n^{-1/9} the scaled loss tends
to infinity (`cap_needed`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {η τ : ℝ} {e : ℝ × ℝ}

/-- The slope of 2x, but 0 on [0, η]. -/
def flatSlope (η x : ℝ) : ℝ := if x ≤ η then 0 else 2

theorem rising_density : H1Density fun x => 2*x := by
  have hd : deriv (fun x : ℝ => 2*x) = fun _ => 2 := by
    funext x; simp
  refine ⟨?_, by rw [hd]; exact intervalIntegrable_const, fun x hx => by linarith [hx.1], ?_⟩
  · exact ((contDiff_const.mul contDiff_id).contDiffOn.exists_lipschitzOnWith (n := 1) (by norm_num)
      (convex_uIcc 0 1) isCompact_uIcc).choose_spec.absolutelyContinuousOnInterval
  · rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem rising_deriv (x : ℝ) : deriv (fun x : ℝ => 2*x) x = 2 := by
  simp

/-- Merge all bins to the left of p. -/
def mergeLeft (B : Bins) (p : ℝ) : Bins := insert (0, p) (B.filter fun e => p ≤ e.1)

theorem mergeLeft_part (hB : FreePartition B) (he : e ∈ B) (hp : 0 < e.1) :
    FreePartition (mergeLeft B e.1) := by
  have h1 := hB.proper e he
  refine ⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, fun t ht => ?_⟩
  · simp only [mergeLeft, Finset.forall_mem_insert, Finset.mem_filter]
    exact ⟨⟨le_rfl, hp, h1.2.1.le.trans h1.2.2⟩, fun g hg => hB.proper g hg.1⟩
  · intro g hg g' hg'
    simp only [mergeLeft, Finset.mem_insert, Finset.mem_filter] at hg hg'
    rcases hg with rfl | hg <;> rcases hg' with rfl | hg'
    · exact .inl rfl
    · exact .inr (.inl hg'.2)
    · exact .inr (.inr hg.2)
    · exact hB.sep g hg.1 g' hg'.1
  · by_cases h : t < e.1
    · exact ⟨(0, e.1), Finset.mem_insert_self _ _, ht.1, h⟩
    · obtain ⟨g, hg, hgt⟩ := hB.covers t ht
      refine ⟨g, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hg, ?_⟩), hgt⟩
      rcases hB.sep g hg e he with rfl | h2 | h2
      · exact le_rfl
      · exact (h (hgt.2.trans_le h2)).elim
      · exact h1.2.1.le.trans h2

theorem unit_congr {u v : ℝ → ℝ} (h : ∀ x ∈ Ico (0:ℝ) 1, u x = v x) :
    ∫ x in (0:ℝ)..1, u x = ∫ x in (0:ℝ)..1, v x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico h

/-- Merging costs nothing where the slope is 0: the criterion falls by the squared distance. -/
theorem merge_crit (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (he : e ∈ B)
    (hp : 0 < e.1) (hη : e.1 ≤ η) :
    slopeCrit X (flatSlope η) B = slopeCrit X (flatSlope η) (mergeLeft B e.1) +
      sqDist (histogram X B) (histogram X (mergeLeft B e.1)) := by
  set A := mergeLeft B e.1
  have hA : FreePartition A := mergeLeft_part hB he hp
  have hbin {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (h : e.1 ≤ x) : ∃ g ∈ B, g ∈ A ∧ x ∈ Ico g.1 g.2 := by
    obtain ⟨g, hg, hgt⟩ := hA.covers x hx
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact (hgt.2.not_ge h).elim
    · exact ⟨g, (Finset.mem_filter.mp hg').1, hg, hgt⟩
  set c := sampleHeight X 0 e.1
  have h1 : ∫ x in (0:ℝ)..1, gapF X B x * flatSlope η x =
      ∫ x in (0:ℝ)..1, gapF X A x * flatSlope η x := by
    refine unit_congr fun x hx => ?_
    by_cases h : x ≤ η
    · simp [flatSlope, h]
    · obtain ⟨g, g1, g2, g3⟩ := hbin hx (hη.trans (not_le.mp h).le)
      rw [gap_bin hX hB g1 (Ico_subset_Icc_self g3), gap_bin hX hA g2 (Ico_subset_Icc_self g3)]
  have h2 (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : histogram X B x ^ 2 - histogram X A x ^ 2 =
      (histogram X B x - histogram X A x) ^ 2 +
        2 * c * (histogram X B x - histogram X A x) := by
    by_cases h : x < e.1
    · rw [hA.histogram_eq X (Finset.mem_insert_self _ _) ⟨hx.1, h⟩]; ring
    · obtain ⟨g, g1, g2, g3⟩ := hbin hx (not_lt.mp h)
      rw [hB.histogram_eq X g1 g3, hA.histogram_eq X g2 g3]; ring
  have i1 := memLp_sq_int (histogram_memLp X B)
  have i2 := memLp_sq_int (histogram_memLp X A)
  have i3 := memLp_sq_int ((histogram_memLp X B).sub (histogram_memLp X A))
  have i4 := hB.histogram_integrable X
  have i5 := hA.histogram_integrable X
  have h3 := unit_congr h2
  simp only [Pi.sub_apply] at i3
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_add i3 ((i4.sub i5).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i4 i5, histogram_one hn hX hB, histogram_one hn hX hA] at h3
  rw [slopeCrit, slopeCrit, h1, sqDist]; linarith

theorem bin_cube (c l r : ℝ) (h : l ≤ r) : (r - l)^3 / 3 ≤ ∫ x in l..r, (c - 2*x)^2 := by
  have e1 : ∫ x in l..r, (c - 2*x)^2 = (r-l)^3/3 + (r-l) * (c - (l+r))^2 := by
    have hd (x : ℝ) : HasDerivAt (fun x => -(c - 2*x)^3/6) ((c - 2*x)^2) x := by
      have := ((((hasDerivAt_id' x).const_mul 2).const_sub c).pow 3).neg.div_const 6
      convert this using 1; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [e1]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (c - (l+r)))]

/-- A histogram with a long bin has a large loss. -/
theorem long_loss (hB : FreePartition B) (X : Fin n → ℝ) (he : e ∈ B) (hη : 0 ≤ η)
    (hl : η/2 ≤ e.2 - e.1) : η^3/24 ≤ histLoss (fun x => 2*x) X B := by
  have hm : MemLp (fun x : ℝ => 2*x) 2 unitVol := FrequencyRule.cont_memLp (by fun_prop)
  have hi := memLp_sq_int ((histogram_memLp X B).sub hm)
  simp only [Pi.sub_apply] at hi
  rw [histLoss, ← bins_sum hB hi]
  have h1 := (hB.proper e he).2.1.le
  refine le_trans ?_ (Finset.single_le_sum (f := fun e => ∫ x in e.1..e.2,
    (histogram X B x - 2*x)^2) (fun g hg => intervalIntegral.integral_nonneg
      (hB.proper g hg).2.1.le fun _ _ => sq_nonneg _) he)
  have h2 : ∫ x in e.1..e.2, (histogram X B x - 2*x)^2 =
      ∫ x in e.1..e.2, (sampleHeight X e.1 e.2 - 2*x)^2 := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
      simp only [hB.histogram_eq X he hx]
  simp only [h2]
  refine le_trans ?_ (bin_cube _ _ _ h1)
  have := pow_le_pow_left₀ (by positivity) hl 3
  linarith [(by ring : (η/2)^3 = η^3/8)]

/-- **Every near minimizer is bad**, on every sample. The bound 1 on the bins is no bound. -/
theorem flat_loss (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hη : 0 < η) (hη1 : η < 1)
    (hB : SlopeFit X 1 (flatSlope η) τ B) : η^3/48 - τ ≤ histLoss (fun x => 2*x) X B := by
  obtain ⟨e, he, h1, h2⟩ := hB.1.1.covers η ⟨hη.le, hη1⟩
  obtain ⟨p0, p1, p2⟩ := hB.1.1.proper e he
  have hτ : 0 ≤ τ := by linarith [hB.2 B hB.1]
  have hc : (0:ℝ) ≤ η^3 := by positivity
  rcases p0.eq_or_lt with h0 | h0
  · have := long_loss hB.1.1 X he hη.le (by linarith)
    linarith
  set A := mergeLeft B e.1
  have hA : FreePartition A := mergeLeft_part hB.1.1 he h0
  have k1 : η^3/24 ≤ histLoss (fun x => 2*x) X A := by
    rcases le_total (η/2) e.1 with h | h
    · exact long_loss hA X (Finset.mem_insert_self _ _) hη.le (by simpa using h)
    · exact long_loss hA X (e := e) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he, le_rfl⟩))
        hη.le (by linarith)
  have k2 := hB.2 A ⟨hA, fun g hg => by have := hA.proper g hg; linarith⟩
  rw [merge_crit hn hX hB.1.1 he h0 h1] at k2
  have hm : MemLp (fun x : ℝ => 2*x) 2 unitVol := FrequencyRule.cont_memLp (by fun_prop)
  have i1 := memLp_sq_int ((histogram_memLp X A).sub hm)
  have i2 := memLp_sq_int ((histogram_memLp X B).sub hm)
  have i3 := memLp_sq_int ((histogram_memLp X B).sub (histogram_memLp X A))
  simp only [Pi.sub_apply] at i1 i2 i3
  have k3 : histLoss (fun x => 2*x) X A ≤ 2 * histLoss (fun x => 2*x) X B +
      2 * sqDist (histogram X B) (histogram X A) := by
    rw [histLoss, histLoss, sqDist, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i2.const_mul 2) (i3.const_mul 2)]
    refine intervalIntegral.integral_mono_on zero_le_one i1
      ((i2.const_mul 2).add (i3.const_mul 2)) fun x _ => ?_
    nlinarith [sq_nonneg (histogram X B x - 2*x + (histogram X B x - histogram X A x))]
  change _ + sqDist (histogram X B) (histogram X A) ≤ _ at k2
  linarith

theorem flatSlope_memLp (η : ℝ) : MemLp (flatSlope η) 2 unitVol := by
  refine MemLp.of_bound (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
  unfold flatSlope; split_ifs <;> norm_num

theorem flatSlope_error (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    sqDist (flatSlope η) (deriv fun x => 2*x) = 4*η := by
  have e : ∀ x, (flatSlope η x - deriv (fun x : ℝ => 2*x) x)^2 = (Iic η).indicator (fun _ => 4) x := by
    intro x
    rw [rising_deriv, flatSlope]
    by_cases h : x ≤ η <;> simp [indicator, h]; norm_num
  rw [sqDist]
  simp_rw [e]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_right hη1, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
    sub_zero, max_eq_left hη, mul_comm]

/-- **Some bound on the bins is needed.** For the density 2x there are slopes, not even random, with
error tending to zero, so that without a bound on the bins the scaled loss of all near minimizers
tends to infinity, uniformly over the samples. Compare `slope_sharp`. -/
theorem cap_needed : ∃ s : ℕ → ℝ → ℝ, (∀ n, MemLp (s n) 2 unitVol) ∧
    Tendsto (fun n => sqDist (s n) (deriv fun x => 2*x)) atTop (𝓝 0) ∧
    ∀ τ : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → ∀ M : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∀ B : Bins,
        SlopeFit X 1 (s n) (τ n) B → M ≤ (n:ℝ)^(2/3:ℝ) * histLoss (fun x => 2*x) X B := by
  let η (n : ℕ) : ℝ := cbrt n ^ (-(1/3):ℝ)
  have hη : Tendsto η atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp FrequencyRule.cbrt_tendsto
  have h0 : ∀ᶠ n in atTop, 0 < η n ∧ η n < 1 ∧ 0 < cbrt n := by
    filter_upwards [FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0, hη.eventually (gt_mem_nhds one_pos)]
      with n h1 h2
    exact ⟨Real.rpow_pos_of_pos h1 _, h2, h1⟩
  refine ⟨fun n => flatSlope (η n), fun n => flatSlope_memLp _, ?_, fun τ hτ M => ?_⟩
  · have : Tendsto (fun n => 4 * η n) atTop (𝓝 0) := by simpa using hη.const_mul 4
    refine this.congr' ?_
    filter_upwards [h0] with n hn using (flatSlope_error hn.1.le hn.2.1.le).symm
  · filter_upwards [h0, eventually_gt_atTop 0, FrequencyRule.cbrt_tendsto.eventually_ge_atTop (48 * (M+1)),
      hτ.eventually (gt_mem_nhds one_pos)] with n h1 hn h2 h3 X hX B hB
    have k := mul_le_mul_of_nonneg_left (flat_loss hn hX h1.1 h1.2.1 hB)
      (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
    have e1 : η n ^ 3 = (cbrt n)⁻¹ := by
      simp only [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1.2.2.le]
      norm_num [Real.rpow_neg_one]
    have e2 : (n:ℝ)^(2/3:ℝ) * (η n ^ 3 / 48) = cbrt n / 48 := by
      have := h1.2.2.ne'
      rw [cbrt_sq, e1]; field_simp
    rw [mul_sub, e2] at k
    linarith

end OracleCount.SlopeRule
