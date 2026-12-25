module

public import PilotCv.Kernel

/-! # Least-squares cross-validation of the bandwidth

The candidates are 1, 1/2, 1/4, …, 2^{-⌊log₂ n⌋}, the dyadic bandwidths in [1/n, 1]. `CvMin X b` says
that b minimizes the criterion `cvCrit` over them. `cv_size`: for all minimizers at once, the loss
plus the risk is o(n^{-2/3}) in probability. Only second moments are used. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotCv
open GeneralPilot KernelSlope
open KernelCv (width levels width_pos exists_width levels_small inv_width_le)
variable {f : ℝ → ℝ} {b : ℝ} {n : ℕ}

/-- **The criterion**, ∫₀¹ g_b² - 2/(n(n-1)) Σ_{i≠j} K_b(X_i,X_j). -/
def cvCrit {n : ℕ} (b : ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, kernelPilot b X x ^ 2) -
    2 / ((n:ℝ) * (n - 1)) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, refKernel b (X p.1) (X p.2)

/-- **b is a cross-validated bandwidth**: it minimizes the criterion over 2^{-j}, 0 ≤ j ≤ log₂ n. -/
def CvMin {n : ℕ} (X : Fin n → ℝ) (b : ℝ) : Prop :=
  (∃ j ≤ Nat.log 2 n, b = (1/2 : ℝ) ^ j) ∧ ∀ i ≤ Nat.log 2 n, cvCrit b X ≤ cvCrit ((1/2 : ℝ) ^ i) X

theorem width_le_one (j : ℕ) : width j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem CvMin.index {X : Fin n → ℝ} (hb : CvMin X b) : ∃ j : Fin (levels n), b = width j ∧
    ∀ i : Fin (levels n), cvScore (refKernel (width j)) X ≤ cvScore (refKernel (width i)) X := by
  obtain ⟨⟨j, hj, rfl⟩, h2⟩ := hb
  exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl, fun i => h2 i (Nat.le_of_lt_succ i.2)⟩

theorem CvMin.pos {X : Fin n → ℝ} (hb : CvMin X b) : 0 < b := by
  obtain ⟨j, rfl, _⟩ := hb.index; exact width_pos j

theorem CvMin.le_one {X : Fin n → ℝ} (hb : CvMin X b) : b ≤ 1 := by
  obtain ⟨j, rfl, _⟩ := hb.index; exact width_le_one j

/-- There is a minimizer for every sample, and it can be chosen measurably. -/
theorem exists_cvMin (n : ℕ) :
    ∃ bh : (Fin n → ℝ) → ℝ, Measurable bh ∧ ∀ X, CvMin X (bh X) := by
  have : Nonempty (Fin (levels n)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  obtain ⟨s, h1, h2⟩ := exists_cv_index (ι := Fin (levels n)) (K := fun j => refKernel (width j))
    (fun j => (refKernel_cont (width_pos j)).measurable) n
  refine ⟨fun X => width (s X), ?_, fun X => ⟨⟨s X, Nat.le_of_lt_succ (s X).2, rfl⟩,
    fun i hi => h2 X ⟨i, Nat.lt_succ_of_le hi⟩⟩⟩
  have h3 : Measurable s := measurable_to_countable' h1
  exact (measurable_from_top (f := fun j : Fin (levels n) => width j)).comp h3

/-- **Selection, one sample.** One variable U with mean O(log n / n) bounds the loss and the risk of
every minimizer. -/
theorem cv_error (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ U : (Fin n → ℝ) → ℝ,
    Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
    ∫ X, U X ∂iidLaw (densLaw f) n ≤ levels n * (C / n) ∧
    ∀ X b, CvMin X b → ∀ k : Fin (levels n),
      sqDist (kernelPilot b X) f + risk f n b ≤ 4 * risk f n (width k) + 2 * (1 / n) + 7 * U X := by
  obtain ⟨C, hC, hE⟩ := linPilot_error h 1 4
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  let M (j : Fin (levels n)) : ℝ := risk f n (width j)
  have hM0 (j : Fin (levels n)) : 0 ≤ M j := risk_nonneg _ _ _
  have he (j : Fin (levels n)) := hE n hn (4 / width j) (refKernel (width j)) (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_width_le (by omega) j) (by norm_num))
    (refKernel_good (width_pos j) (width_le_one j)) (M j) rfl
  let U (X : Fin n → ℝ) := errSum (fun j : Fin (levels n) => shiftScore f (refKernel (width j)) X)
    (fun j : Fin (levels n) => sqDist (linPilot (refKernel (width j)) X) f) M (1 / n)
  refine ⟨U, integrable_finsetSum _ fun j _ => (he j).1.div_const _, fun X => ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun (j : Fin (levels n)) _ => by have := hM0 j; positivity
  · have e : ∫ X, U X ∂iidLaw (densLaw f) n = ∑ j : Fin (levels n), ∫ X,
        ((shiftScore f (refKernel (width j)) X - M j) ^ 2 +
        (sqDist (linPilot (refKernel (width j)) X) f - M j) ^ 2) / (M j + 1 / n)
          ∂iidLaw (densLaw f) n := integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    have hp : 0 < M j + 1 / n := by linarith [hM0 j]
    rw [integral_div, div_le_iff₀ hp]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro X b hb k
    obtain ⟨j, rfl, hj⟩ := hb.index
    exact selection_sum (S := fun j : Fin (levels n) => shiftScore f (refKernel (width j)) X)
      (L := fun j : Fin (levels n) => sqDist (linPilot (refKernel (width j)) X) f) (M := M)
      (h := j) (k := k) (by simp only [shiftScore]; linarith [hj k]) hM0 hη

/-- **Some candidate has risk o(n^{-2/3}).** -/
theorem best_width (h : H1Density f) : ∃ k : ∀ n : ℕ, Fin (levels n),
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * risk f n (width (k n))) atTop (𝓝 0) := by
  have hne (n : ℕ) : Nonempty (Fin (levels n)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  choose k hk using fun n : ℕ => Finite.exists_min fun j : Fin (levels n) => risk f n (width j)
  refine ⟨k, tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (mul_nonneg (by positivity) (risk_nonneg _ _ _)), fun ε hε => ?_⟩⟩
  -- The comparison width is about M n^{-1/3}, with M fixed and large.
  let M : ℝ := 1 + 16 / ε
  have hM0 : 0 < M := by positivity
  have hM1 : 8 / M < ε / 2 := by
    rw [div_lt_div_iff₀ hM0 zero_lt_two]
    have : ε * M = ε + 16 := by simp only [M]; field_simp
    linarith
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨δ, hδ, hρδ⟩ := Metric.eventually_nhds_iff.mp
    ((biasRate_tendsto h).eventually_lt_const (show 0 < ε / (2 * M ^ 2) by positivity))
  filter_upwards [eventually_ge_atTop 1, hT.eventually_gt_atTop (M / δ),
    hT.eventually_ge_atTop M, hT.eventually_ge_atTop (2 / M)] with n hn h1 h2 h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by positivity
  have hT2 : (n:ℝ)^(2/3:ℝ) = T ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT3 : (n:ℝ) = T ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT1 : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  obtain ⟨j, hj1, hj2⟩ := exists_width (n := n) (y := M / T) (by positivity)
    ((div_le_one hT0).mpr h2) (by
      have e : 2 / (M / T) = 2 / M * T := by field_simp
      rw [e, hT3]
      calc 2 / M * T ≤ T * T := by gcongr
        _ ≤ T * T * T := le_mul_of_one_le_right (by positivity) hT1
        _ = T ^ 3 := by ring)
  refine (mul_le_mul_of_nonneg_left (hk n j) (by positivity)).trans_lt ?_
  set b := width j
  have hb0 : 0 < b := width_pos j
  have hbd : biasRate f b < ε / (2 * M ^ 2) := by
    refine hρδ ?_
    rw [Real.dist_0_eq_abs, abs_of_pos hb0]
    refine hj2.trans_lt ?_
    rw [div_lt_comm₀ hT0 hδ]; exact h1
  have hr := risk_le h (by omega : 0 < n) hb0 (width_le_one j)
  have e1 : T ^ 2 * (b ^ 2 * biasRate f b) ≤ ε / 2 := by
    have h4 : T * b ≤ M := by rw [le_div_iff₀ hT0] at hj2; linarith
    calc T ^ 2 * (b ^ 2 * biasRate f b) = (T * b) ^ 2 * biasRate f b := by ring
      _ ≤ M ^ 2 * (ε / (2 * M ^ 2)) := by have := biasRate_nonneg f b; gcongr
      _ = _ := by field_simp
  have e2 : T ^ 2 * (4 / b / n) ≤ 8 / M := by
    have h4 : T ^ 2 * (4 / b / n) = 4 / (T * b) := by rw [hT3]; field_simp
    have h5 : M / 2 ≤ T * b := by rw [div_div, div_le_iff₀ (by positivity)] at hj1; linarith
    rw [h4]
    calc _ ≤ 4 / (M / 2) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [hT2]
  calc _ ≤ T ^ 2 * (b ^ 2 * biasRate f b + 4 / b / n) := by gcongr
    _ < ε := by rw [mul_add]; linarith

/-- **Cross-validation, in probability.** There is a deterministic μ_n = o(n^{-2/3}) that bounds the
loss plus the risk of all minimizers of the criterion at once, with probability tending to one. The
risk is that of the deterministic bandwidth b, taken at the minimizer. This includes the uniform
density. -/
theorem cv_size (h : H1Density f) : ∃ μ : ℕ → ℝ, (∀ n, 0 ≤ μ n) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧
      μ n < sqDist (kernelPilot b X) f + risk f n b}) atTop (𝓝 0) := by
  have := h.prob
  obtain ⟨C, hC, hU⟩ := cv_error h
  obtain ⟨k, hk⟩ := best_width h
  let q (n : ℕ) : ℝ := (levels n : ℝ) / (n:ℝ)^(1/3:ℝ)
  have hq : Tendsto (fun n => √(q n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp levels_small
    rwa [Real.sqrt_zero] at this
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => 4 * risk f n (width (k n)) + 2 * (1 / n) + 7 * (√(q n) / (n:ℝ)^(2/3:ℝ)),
    fun n => ?_, ?_, ?_⟩
  · have := risk_nonneg f n (width (k n)); positivity
  · have h1 : Tendsto (fun n : ℕ => 4 * ((n:ℝ)^(2/3:ℝ) * risk f n (width (k n))) +
        2 * (1 / (n:ℝ)^(1/3:ℝ)) + 7 * √(q n)) atTop (𝓝 0) := by
      simpa using ((hk.const_mul 4).add ((hT.const_div_atTop 1).const_mul 2)).add (hq.const_mul 7)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have e : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have e2 : (n:ℝ)^(2/3:ℝ) * (1 / n) = 1 / (n:ℝ)^(1/3:ℝ) := by
      nth_rw 2 [e]; field_simp
    rw [← e2]; field_simp
  · have h1 : Tendsto (fun n => ENNReal.ofReal (C * √(q n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hq.const_mul C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨U, u1, u2, u3, u4⟩ := hU n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq0 : 0 < q n := by
      have : (0:ℝ) < levels n := by exact_mod_cast Nat.succ_pos _
      positivity
    set t := √(q n) / (n:ℝ)^(2/3:ℝ) with ht
    have ht0 : 0 < t := by positivity
    have h2 : {X : Fin n → ℝ | ∃ b, CvMin X b ∧ 4 * risk f n (width (k n)) + 2 * (1 / n) + 7 * t <
        sqDist (kernelPilot b X) f + risk f n b} ⊆ {X | t ≤ U X} := by
      rintro X ⟨b, hb, hX⟩
      have := u4 X b hb (k n)
      simp only [mem_ofPred_eq]; linarith
    refine (measure_mono h2).trans ?_
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ u2) u1 t
    have h4 : (iidLaw (densLaw f) n).real {X | t ≤ U X} ≤ C * √(q n) := by
      refine le_of_mul_le_mul_left (h3.trans (u3.trans_eq ?_)) ht0
      have e : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      have e1 {A B L : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : (n:ℝ) = A * B) :
          L * (C / n) = C * (L / B) / A := by rw [hn]; field_simp
      have e2 : (levels n : ℝ) * (C / n) = C * q n / (n:ℝ)^(2/3:ℝ) :=
        e1 (by positivity) (by positivity) e
      rw [e2, ht]
      nth_rw 1 [← Real.mul_self_sqrt hq0.le]
      ring
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h4

/-- **The loss is o(n^{-2/3}) in probability**, for all minimizers at once and every density in
H¹[0,1]. -/
theorem cv_loss (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧
      ε < (n:ℝ)^(2/3:ℝ) * sqDist (kernelPilot b X) f}) atTop (𝓝 0) := by
  obtain ⟨μ, _, h1, h2⟩ := cv_size h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1.eventually_lt_const hε] with n hn
  refine measure_mono ?_
  rintro X ⟨b, hb, hX⟩
  have h3 := lt_of_mul_lt_mul_left (hn.trans hX) (by positivity)
  exact ⟨b, hb, h3.trans_le (le_add_of_nonneg_right (risk_nonneg _ _ _))⟩

end OracleCount.PilotCv
