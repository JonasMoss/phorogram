module

public import FrequencyRule.Risk
public import FrequencyRule.Compare
public import GeneralPilot.Spline

/-! # The number of frequencies chosen by cross-validation

`freq_pilot`: the selected cosine series has risk o(n^{-2/3}).
`freq_small`: the mean of the selected number of frequencies is o(n^{1/3}). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ}

instance (n : ℕ) : Nonempty (Fin (cosLevels n)) := ⟨⟨0, Nat.succ_pos _⟩⟩

/-- Every candidate is at most n^{1/3}. -/
theorem freq_le (hn : 1 ≤ n) (j : Fin (cosLevels n)) : ((2^(j:ℕ) : ℕ):ℝ) ≤ cbrt n := by
  refine le_trans ?_ (top_le hn)
  exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp j.2)

theorem cbrt_sq (n : ℕ) : (n:ℝ)^(2/3:ℝ) = cbrt n ^ 2 := by
  rw [cbrt, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem cbrt_tendsto : Tendsto cbrt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem cos_good (hn : 1 ≤ n) (j : Fin (cosLevels n)) :
    GoodKernel 1 (3 * n) (cosKer (2^(j:ℕ))) := by
  have h := goodKernel_cosKer (2^(j:ℕ))
  refine ⟨h.meas, h.op, h.adj, h.col_memLp, fun t ht => (h.col t ht).trans ?_⟩
  have h1 := freq_le hn j
  have h2 := cbrt_ge_one hn
  have h3 := cbrt_cube n
  have h4 : cbrt n ≤ cbrt n ^ 3 := le_self_pow₀ h2 (by norm_num)
  linarith

/-- Loss and risk of the selected estimate, together, are o(n^{-2/3}) in mean. -/
theorem freq_table (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) :
    (∀ n, 2 ≤ n → Integrable (fun X => sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f)
      (sampleLaw f n) ∧ Integrable (fun X => ∫ Y, sqDist (linPilot (cosKer (2^(s n X : ℕ))) Y) f
        ∂sampleLaw f n) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => cbrt n ^ 2 * (∫ X, sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f
        ∂sampleLaw f n + ∫ X, ∫ Y, sqDist (linPilot (cosKer (2^(s n X : ℕ))) Y) f
        ∂sampleLaw f n ∂sampleLaw f n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcv⟩ := cv_risk_table h 1 3
  have ht (n : ℕ) (hn : 2 ≤ n) := hcv n hn (fun j : Fin (cosLevels n) => cosKer (2^(j:ℕ)))
    (cos_good (by omega)) (s n) (hs n).meas (hs n).min _ fun _ => rfl
  refine ⟨fun n hn => ⟨(ht n hn).1, (ht n hn).2.1⟩, ?_⟩
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le ?_,
    fun ε hε => ?_⟩
  · exact mul_nonneg (sq_nonneg _) (add_nonneg (integral_nonneg fun X => sqDist_nonneg _ _)
      (integral_nonneg fun X => integral_nonneg fun Y => sqDist_nonneg _ _))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 12 / (2:ℝ)^a < ε/3 := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (36/ε) (one_lt_two (α := ℝ))
    refine ⟨a, ?_⟩
    rw [div_lt_iff₀ hε] at ha
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hJ : Tendsto (fun n => 2^(top n - a)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).comp
      ((tendsto_sub_atTop_nat a).comp top_tendsto)
  have hb := ((bias_small h).comp hJ).const_mul (16 * ((2:ℝ)^a)^2)
  have hl : Tendsto (fun n : ℕ => C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m:ℝ)^1 / (2:ℝ)^m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have h2 : Tendsto (fun m : ℕ => 1 / (2:ℝ)^m) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    have h3 := (((h1.add h2).const_mul C)).comp top_tendsto
    simp only [add_zero, mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, pow_one]; ring
  simp only [mul_zero] at hb
  filter_upwards [eventually_ge_atTop 2, top_tendsto.eventually_ge_atTop a,
    hb.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
    hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn hna hb hl
  have hk := (ht n hn).2.2 ⟨top n - a, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  rw [Fintype.card_fin] at hk
  have hr := (linPilot_risk_le h (goodKernel_cosKer (2^(top n - a))) (by omega : 0 < n)).2
  have hT1 : _ ≤ cbrt n := top_le (n := n) (by omega)
  have hT2 : cbrt n < _ := lt_top n
  have hT4 := cbrt_cube n
  have hJa : ((2^top n : ℕ):ℝ) = (2:ℝ)^a * ((2^(top n - a) : ℕ):ℝ) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' hna]
  simp only [Function.comp_apply] at hb
  have hz := sqDist_nonneg (lowPart (2^(top n - a)) f) f
  have hQ1 : (1:ℝ) ≤ ((2^(top n - a) : ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
  change _ ≤ sqDist (lowPart (2^(top n - a)) f) f + _ at hr
  have hT : 0 < cbrt n := lt_of_lt_of_le (by positivity) hT1
  set T := cbrt n
  set Q := ((2^(top n - a) : ℕ):ℝ)
  have hQ : 0 < Q := by positivity
  set z := sqDist (lowPart (2^(top n - a)) f) f
  have h1 : T^2 * (4 * z) ≤ 16 * ((2:ℝ)^a)^2 * (Q^2 * z) := by
    have : T^2 ≤ (2 * ((2:ℝ)^a * Q))^2 := by
      refine pow_le_pow_left₀ hT.le ?_ 2
      rw [← hJa]; exact hT2.le
    nlinarith
  have h2 : T^2 * (4 * ((1 + 2*Q) / n)) ≤ 12 / (2:ℝ)^a := by
    have e : T^2 * (4 * ((1 + 2*Q) / n)) = 4 * (1 + 2*Q) / T := by rw [hT4]; field_simp
    rw [e, div_le_div_iff₀ hT (by positivity)]
    rw [hJa] at hT1
    nlinarith [mul_le_mul_of_nonneg_left hQ1 (by positivity : 0 ≤ (2:ℝ)^a)]
  have h3 : T^2 * (C * (cosLevels n : ℝ) / n) ≤ C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n := by
    have e0 : (cosLevels n : ℝ) = (top n:ℝ) + 1 := by exact_mod_cast rfl
    have e : T^2 * (C * (cosLevels n:ℝ) / n) = C * (((top n:ℕ):ℝ) + 1) / T := by
      rw [hT4, e0]; field_simp
    rw [e]
    push_cast at hT1
    gcongr
  have h4 := mul_le_mul_of_nonneg_left (hk.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hr zero_le_four) _)) (sq_nonneg T)
  refine h4.trans_lt ?_
  have e : T^2 * (4 * (z + (1 + 2*Q)/n) + C * (cosLevels n:ℝ)/n) =
    T^2 * (4 * z) + T^2 * (4 * ((1 + 2*Q) / n)) + T^2 * (C * (cosLevels n : ℝ) / n) := by ring
  rw [e]
  linarith

/-- **The selected cosine series** has risk o(n^{-2/3}). -/
theorem freq_pilot (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) :
    (∀ n, 2 ≤ n → Integrable (fun X => sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f)
      (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => cbrt n ^ 2 * ∫ X, sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f
        ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := freq_table h hs
  refine ⟨fun n hn => (h1 n hn).1, squeeze_zero (fun n => ?_) (fun n => ?_) h2⟩
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun X => sqDist_nonneg _ _)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (integral_nonneg fun X => integral_nonneg fun Y => sqDist_nonneg _ _)) (sq_nonneg _)

/-- **The selected number of frequencies** is o(n^{1/3}) in mean. -/
theorem freq_small (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) :
    (∀ n, Integrable (fun X => ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => ∫ X, ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n ∂sampleLaw f n) atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  have hi (n : ℕ) : Integrable (fun X => ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n) (sampleLaw f n) :=
    integrable_select (L := fun (j : Fin (cosLevels n)) (_ : Fin n → ℝ) =>
      ((2^(j:ℕ) : ℕ):ℝ) / cbrt n) (fun j => integrable_const _) (hs n).meas
  refine ⟨hi, ?_⟩
  obtain ⟨h1, h2⟩ := freq_table h hs
  set G := 5/2 * ∫ x in (0:ℝ)..1, f x ^ 2
  have h3 := (h2.const_mul 2).add (cbrt_tendsto.const_div_atTop G)
  rw [mul_zero, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X => ?_) ?_ h3
  · unfold cbrt; positivity
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hT : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one (by omega))
  have hc := cbrt_cube n
  have hpt (X : Fin n → ℝ) : ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n ≤
      2 * cbrt n ^ 2 * ∫ Y, sqDist (linPilot (cosKer (2^(s n X : ℕ))) Y) f ∂sampleLaw f n +
        G / cbrt n := by
    have h4 := mul_le_mul_of_nonneg_left (freq_le_risk h (by omega : 0 < n) (2^(s n X : ℕ)))
      (sq_nonneg (cbrt n))
    have e1 : cbrt n ^ 2 * (((2^(s n X : ℕ) : ℕ):ℝ) / n) = ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n := by
      rw [hc]; field_simp
    have e2 : cbrt n ^ 2 * (G / n) = G / cbrt n := by rw [hc]; field_simp
    rw [e1, mul_add, e2] at h4
    linarith
  refine (integral_mono (hi n) (((h1 n hn).2.const_mul _).add (integrable_const _)) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((h1 n hn).2.const_mul _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have h5 : 0 ≤ ∫ X, sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f ∂sampleLaw f n :=
    integral_nonneg fun X => sqDist_nonneg _ _
  nlinarith [mul_nonneg (sq_nonneg (cbrt n)) h5]

end OracleCount.FrequencyRule
