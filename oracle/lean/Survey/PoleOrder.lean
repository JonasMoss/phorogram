import Survey.FlatRule

/-! # The pruned tree at a steep pole: the exact order

At the pole (1-β) x^(-β) the rule of `Survey.flat_rule` may not cut an interval at 0 with few observations. So its bin at 0
has at least a fixed multiple of the mass log n / n, and there the histogram is constant and the density is not. -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.TameRisk

variable {lam K β : ℝ} {B : ∀ n, Sample n → Bins} {n : ℕ}

/-- The distance of the pole from a constant on (0,w]. -/
theorem pole_const (h0 : 0 < β) (h1 : β < 1/2) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (v : ℝ) :
    β^2/(1-2*β) * w^(1-2*β) ≤ ∫ x in (0:ℝ)..w, (v - pole β x)^2 := by
  have hb : 0 < 1-2*β := by linarith
  have i1 : IntervalIntegrable (fun x : ℝ => x^(-(2*β))) volume 0 w :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun x : ℝ => x^(-β)) volume 0 w :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have e : ∫ x in (0:ℝ)..w, (v - pole β x)^2 =
      ∫ x in (0:ℝ)..w, ((1-β)^2 * x^(-(2*β)) - 2*v*(1-β) * x^(-β) + v^2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hw.le] at hx
    have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hw1⟩
    have a1 : pole β x = (1-β) * x^(-β) := Shape.pow_eq hx'
    have a2 : x^(-(2*β)) = (x^(-β))^2 := by rw [← Real.rpow_mul_natCast hx.1.le]; congr 1; push_cast; ring
    rw [a1, a2]; ring
  rw [e, intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have e1 : w^(-(2*β)+1) = w * (w^(-β))^2 := by
    rw [← Real.rpow_mul_natCast hw.le, Real.rpow_add hw, Real.rpow_one, mul_comm]; congr 2; push_cast; ring
  have e2 : w^(-β+1) = w * w^(-β) := by rw [Real.rpow_add hw, Real.rpow_one, mul_comm]
  have e3 : w^(1-2*β) = w * (w^(-β))^2 := by rw [← e1]; congr 1; ring
  rw [e1, e2, e3]
  set t := w^(-β)
  have h2 : (1-β)^2 * ((w*t^2 - 0)/(-(2*β)+1)) - 2*v*(1-β)*((w*t - 0)/(-β+1)) + (w-0) • v^2 -
      β^2/(1-2*β) * (w*t^2) = w*(v-t)^2 := by
    have a4 : 1-β ≠ 0 := by linarith
    obtain ⟨D, hD⟩ : ∃ D, D = 1-2*β := ⟨_, rfl⟩
    have a3 : D ≠ 0 := by rw [hD]; exact hb.ne'
    rw [smul_eq_mul, show -(2*β)+1 = D by rw [hD]; ring, show -β+1 = 1-β by ring, ← hD,
      show (1-β)^2 = β^2 + D by rw [hD]; ring]
    field_simp; ring
  have : 0 ≤ w*(v-t)^2 := by positivity
  linarith

/-- The bin at 0 of a tree that does not cut [0,2^(-J)). -/
theorem bin_at_zero {T : Finset (ℕ × ℕ)} {J : ℕ} (hJ : (J,0) ∉ T) :
    ∃ m ≤ J, ((0:ℝ), 1/2^m) ∈ treeBins T := by
  classical
  have h : ∃ m, (m,0) ∉ T := ⟨J, hJ⟩
  refine ⟨Nat.find h, Nat.find_min' h hJ, Finset.mem_image.mpr ⟨(Nat.find h, 0), Finset.mem_sdiff.mpr ⟨?_, Nat.find_spec h⟩,
    by simp [dyad]⟩⟩
  rcases hm : Nat.find h with _ | m
  · exact Finset.mem_insert_self _ _
  · have h1 : (m,0) ∈ T := by
      by_contra hc
      have := Nat.find_min' h hc
      omega
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(m,0), h1, rfl⟩))

/-- The loss at the pole of a tree that does not cut [0,2^(-J)). -/
theorem pole_loss (h0 : 0 < β) (h1 : β < 1/2) {T : Finset (ℕ × ℕ)} (hT : CutTree n T) {J : ℕ} (hJ : (J,0) ∉ T)
    (X : Sample n) : β^2/(1-2*β) * (1/2^J)^(1-2*β) ≤ loss (pole β) (hist X (treeBins T)) := by
  obtain ⟨m, hm, he⟩ := bin_at_zero hJ
  have hP : FreePartition (treeBins T) := PrunedTree.IsTree.partition hT
  have hw : (0:ℝ) < 1/2^m := by positivity
  have hw1 : (1:ℝ)/2^m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hb : 0 < 1-2*β := by linarith
  have h2 : (1/2^J:ℝ)^(1-2*β) ≤ (1/2^m)^(1-2*β) := by
    gcongr; norm_num
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
    ((pole_const h0 h1 hw hw1 (sampleHeight X 0 (1/2^m))).trans ?_)
  have hi : IntegrableOn (fun x => (hist X (treeBins T) x - pole β x)^2) (Ioc 0 1) := by
    have a1 : MemLp (hist X (treeBins T)) 2 GeneralPilot.unitVol := by
      rw [hist_eq]; exact GeneralPilot.histogram_memLp X _
    exact (a1.sub (Shape.pow_dens h1).two).integrable_sq
  rw [loss, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hw.le]
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi (ae_of_all _ fun x => sq_nonneg _)
    (ae_of_all _ (Ioc_subset_Ioc_right hw1)))
  rw [← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  rw [hist_eq, hP.histogram_eq X he hx]

/-- The number of observations in a bin has the mean n ∫f. -/
theorem count_mean {f : ℝ → ℝ} [IsProbabilityMeasure (law (Icc 0 1) f)] (e : ℝ × ℝ) :
    ∫⁻ X, (count X e : ℝ≥0∞) ∂samples f n = n * law (Icc 0 1) f (Ico e.1 e.2) := by
  have h (X : Sample n) : (count X e : ℝ≥0∞) = ∑ i, (Ico e.1 e.2).indicator 1 (X i) := by
    rw [count, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by by_cases hx : X i ∈ Ico e.1 e.2 <;> simp [hx]
  have hm : Measurable ((Ico e.1 e.2).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Ico
  simp only [h]
  rw [lintegral_finsetSum (f := fun (i : Fin n) (X : Sample n) => (Ico e.1 e.2).indicator (1 : ℝ → ℝ≥0∞) (X i)) _
    fun i _ => hm.comp (measurable_pi_apply i)]
  have h2 (i : Fin n) : ∫⁻ X, (Ico e.1 e.2).indicator (1 : ℝ → ℝ≥0∞) (X i) ∂samples f n =
      law (Icc 0 1) f (Ico e.1 e.2) := by
    rw [samples, (measurePreserving_eval (fun _ : Fin n => law (Icc 0 1) f) i).lintegral_comp hm,
      lintegral_indicator_one measurableSet_Ico]
  simp [h2]

theorem measurable_count (e : ℝ × ℝ) : Measurable fun X : Sample n => count X e := by
  have h (X : Sample n) : count X e = ∑ i, (Ico e.1 e.2).indicator 1 (X i) := by
    rw [count, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hx : X i ∈ Ico e.1 e.2 <;> simp [hx]
  simp only [h]
  exact Finset.measurable_sum _ fun i _ => (measurable_one.indicator measurableSet_Ico).comp (measurable_pi_apply i)

theorem pole_prob (h1 : β < 1/2) : IsProbabilityMeasure (law (Icc 0 1) (pole β)) := by
  have h := Shape.pow_dens h1
  rw [law_eq]
  exact PrunedTree.law_prob (fun x _ => h.nonneg x) h.mass h.int_one

theorem pole_mass (h1 : β < 1/2) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    law (Icc 0 1) (pole β) (Ico 0 w) = ENNReal.ofReal (w^(1-β)) := by
  have h := Shape.pow_dens h1
  have i2 : IntervalIntegrable (fun x : ℝ => x^(-β)) volume 0 w :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have e : ∫ x in Ico 0 w, pole β x = w^(1-β) := by
    rw [integral_Ico_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc (g := fun x => (1-β) * x^(-β)) fun x hx =>
      Shape.pow_eq ⟨hx.1, hx.2.trans hw1⟩, ← intervalIntegral.integral_of_le hw.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
      show -β+1 = 1-β by ring]
    have : 1-β ≠ 0 := by linarith
    field_simp; ring
  have hi : IntegrableOn (pole β) (Ico 0 w) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]; exact h.int_one.mono_set (Ioc_subset_Ioc_right hw1)
  rw [law, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict_of_subset (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hw1)), ← e,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h.nonneg)]

/-- With probability at least 3/4 a light interval has few observations. -/
theorem few_likely (h1 : β < 1/2) {w k : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hk : 0 < k)
    (h : 4 * (n * w^(1-β)) ≤ k) : 3/4 ≤ samples (pole β) n {X | (count X (0,w) : ℝ) < k} := by
  have := pole_prob h1
  have : IsProbabilityMeasure (samples (pole β) n) := by unfold samples; infer_instance
  have hm := measurable_count (n := n) (0,w)
  have hE : MeasurableSet {X : Sample n | (count X (0,w) : ℝ) < k} :=
    measurableSet_lt (measurable_from_nat.comp hm) measurable_const
  have h2 : samples (pole β) n {X | (count X (0,w) : ℝ) < k}ᶜ ≤ 1/4 := by
    have h3 := mul_meas_ge_le_lintegral (μ := samples (pole β) n) (f := fun X => (count X (0,w) : ℝ≥0∞))
      (measurable_from_nat.comp hm) (ENNReal.ofReal k)
    rw [count_mean, pole_mass h1 hw hw1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg] at h3
    have e : ({X : Sample n | (count X (0,w) : ℝ) < k}ᶜ : Set (Sample n)) =
        {X | ENNReal.ofReal k ≤ (count X (0,w) : ℝ≥0∞)} := by
      ext X
      rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
    rw [e]
    have hk0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
    rw [← ENNReal.mul_le_mul_iff_right hk0 ENNReal.ofReal_ne_top]
    refine h3.trans ?_
    rw [show (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_mul hk.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 := prob_add_prob_compl (μ := samples (pole β) n) hE
  have h5 : samples (pole β) n {X | (count X (0,w) : ℝ) < k} = 1 - samples (pole β) n {X | (count X (0,w) : ℝ) < k}ᶜ :=
    ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h4
  rw [h5]
  refine le_trans (ENNReal.le_sub_of_add_le_right (by norm_num) ?_) (tsub_le_tsub_left h2 1)
  rw [ENNReal.div_add_div_same]; norm_num

/-- **The loss at the pole is real.** Every rule that takes a tree with the largest gain minus lam times the price, among the
trees that cut only intervals with at least K log n observations, has at least this mean loss at (1-β) x^(-β), for large n.
Here K > 0 and lam are any numbers, and 0 < β < 1/2. -/
theorem FlatRule.pole_low (hB : FlatRule lam K B) (hK : 0 < K) (h0 : 0 < β) (h1 : β < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (Real.log n / n)^((1-2*β)/(1-β))) ≤
      ∫⁻ X, ENNReal.ofReal (loss (pole β) (hist X (B n X))) ∂samples (pole β) n := by
  have hb : 0 < 1-2*β := by linarith
  have hb1 : 0 < 1-β := by linarith
  set r := (1-2*β)/(1-β) with hr
  refine ⟨3/4 * (β^2/(1-2*β) * ((1/2)^(1-2*β) * (K/4)^r)), by positivity, ?_⟩
  have hlim : ∀ᶠ n : ℕ in atTop, K/4 * (Real.log n / n) < 1 := by
    have h2 : Tendsto (fun n : ℕ => Real.log n/n) atTop (nhds 0) := PrunedTree.FloorTame.log_div_zero
    have h3 := h2.const_mul (K/4)
    rw [mul_zero] at h3
    exact h3.eventually_lt_const one_pos
  filter_upwards [hlim, eventually_ge_atTop 2] with n hs1 hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn1
  set q := Real.log n / n with hq
  have hq0 : 0 < q := by positivity
  have hs0 : 0 < K/4*q := by positivity
  set W := (K/4*q)^(1/(1-β)) with hW
  have hW0 : 0 < W := by positivity
  have hW1 : W ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by positivity)
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hW0 hW1 (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  set w : ℝ := 1/2^(m+1) with hw
  have ew : w = (1/2)^(m+1) := by rw [hw, one_div_pow]
  have hw0 : 0 < w := by positivity
  have hwW : W/2 ≤ w := by rw [ew, pow_succ]; linarith
  have hw1 : w ≤ 1 := by rw [ew]; exact hm1.le.trans hW1
  have hmass : 4 * (n * w^(1-β)) ≤ K * Real.log n := by
    have a1 : w^(1-β) ≤ K/4*q := by
      calc _ ≤ W^(1-β) := by rw [ew]; gcongr
        _ = _ := by rw [hW, ← Real.rpow_mul hs0.le, one_div, inv_mul_cancel₀ hb1.ne', Real.rpow_one]
    calc _ ≤ 4 * (n * (K/4*q)) := by gcongr
      _ = _ := by rw [hq]; field_simp
  have hP := few_likely (n := n) h1 hw0 hw1 (by positivity) hmass
  set E := {X : Sample n | (count X (0,w) : ℝ) < K * Real.log n} with hE
  have hEm : MeasurableSet E := measurableSet_lt (measurable_from_nat.comp (measurable_count _)) measurable_const
  set L := β^2/(1-2*β) * w^(1-2*β) with hL
  have hlow : ∀ X ∈ E, ENNReal.ofReal L ≤ ENNReal.ofReal (loss (pole β) (hist X (B n X))) := fun X hX => by
    obtain ⟨T, hT, hBT, -⟩ := hB n X
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hBT]
    refine pole_loss h0 h1 hT.1 (J := m+1) (fun hc => ?_) X
    have a1 := hT.2 _ hc
    rw [show dyad (m+1, 0) = (0, w) by simp [dyad, hw]] at a1
    exact (not_lt.mpr a1) hX
  calc _ ≤ ENNReal.ofReal (3/4 * L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have a2 : (1/2:ℝ)^(1-2*β) * (K/4)^r * q^r ≤ w^(1-2*β) := by
          calc _ = (W/2)^(1-2*β) := by
                rw [mul_assoc, ← Real.mul_rpow (by positivity) hq0.le, div_eq_mul_one_div W 2, mul_comm W,
                  Real.mul_rpow (by norm_num) hW0.le, hW, ← Real.rpow_mul hs0.le]
                congr 2; rw [hr]; field_simp
            _ ≤ _ := by gcongr
        calc _ = 3/4 * (β^2/(1-2*β) * ((1/2:ℝ)^(1-2*β) * (K/4)^r * q^r)) := by ring
          _ ≤ _ := by rw [hL]; gcongr
    _ = ENNReal.ofReal L * (3/4) := by
        rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal L * samples (pole β) n E := by gcongr
    _ = ∫⁻ X in E, ENNReal.ofReal L ∂samples (pole β) n := by rw [setLIntegral_const]
    _ ≤ ∫⁻ X in E, ENNReal.ofReal (loss (pole β) (hist X (B n X))) ∂samples (pole β) n :=
        setLIntegral_mono' hEm hlow
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The exact order at a steep pole.** The rule of `Survey.flat_rule`, which takes a tree with the largest gain minus 2500
times the price and cuts only intervals with at least 100 log n observations, has a mean loss of the order
(log n / n)^((1-2β)/(1-β)) at (1-β) x^(-β) for 1/4 < β < 1/2. One rule serves all β. -/
theorem pole_order : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧ ∀ β : ℝ, 1/4 < β → β < 1/2 →
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      c * (Real.log n / n)^((1-2*β)/(1-β)) ≤ ∫ X, loss (pole β) (hist X (B n X)) ∂samples (pole β) n ∧
      ∫ X, loss (pole β) (hist X (B n X)) ∂samples (pole β) n ≤ A * (Real.log n / n)^((1-2*β)/(1-β)) := by
  obtain ⟨B, hr, -, hB, h4⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  refine ⟨B, hr, hB, fun β hb h1 => ?_⟩
  have h0 : 0 < β := by linarith
  have h := Shape.pow_dens h1
  obtain ⟨c, hc, low⟩ := hB.pole_low (by norm_num) h0 h1
  obtain ⟨A, hA, up⟩ := (h4.pole (by norm_num) (by norm_num) h0 h1).2.2 hb
  refine ⟨c, A, hc, hA, ?_⟩
  filter_upwards [low, up, eventually_ge_atTop 2] with n low up hn
  refine ⟨?_, up⟩
  have hi := (h4 (pole β) (fun x _ => h.nonneg x) h.mass (by rw [unit_eq]; exact h.two) n hn).1
  have hp (X : Sample n) : 0 ≤ loss (pole β) (hist X (B n X)) :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)] at low
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)).mp low

end Survey
