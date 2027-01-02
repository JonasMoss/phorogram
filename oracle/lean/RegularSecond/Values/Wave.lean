module

public import RegularSecond.Values.WaveCross

/-! # The stage that makes one number of bins much better than all others

The slope of $b\sin(\pi Nx)$ is added with $N=M^5$, $b=M^{-6}$ and M even. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k : ℝ → ℝ} {m n N : ℕ}

theorem Good.memLp (H : Good h) : MemLp h 2 (volume.restrict (Icc 0 1)) := H.slope

theorem lip_waveSlope (b : ℝ) (N : ℕ) :
    ∃ L, 0 ≤ L ∧ ∀ x y, |waveSlope b N x - waveSlope b N y| ≤ L * |x - y| := by
  refine ⟨|b * (π * N)| * (π * N), by positivity, fun x y => ?_⟩
  have h1 : |cos (π * N * x) - cos (π * N * y)| ≤ π * N * |x - y| := by
    refine (abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * N)]
  rw [waveSlope, waveSlope, ← mul_sub, abs_mul, mul_assoc |b * (π * N)|]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem memLp_of_continuous (hk : Continuous k) : MemLp k 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq hk.aestronglyMeasurable]
  exact (hk.pow 2).integrableOn_Icc

/-- The rough risk after adding a slope k. -/
theorem rough_add (H : Good h) (hk : Continuous k) (H2 : Adm fun t => h t + k t) (hm : 0 < m) (n : ℕ) :
    rough (fun t => h t + k t) n m = rough h n m + ((∫ x in Ioc (0:ℝ) 1, prim k x ^ 2) -
      proj (prim k) m) + 2 * cross (dens h) (prim k) m := by
  have cp : Continuous (prim k) := intervalIntegral.continuous_primitive
    (fun a b => hk.intervalIntegrable a b) 0
  rw [rough, rough, bias_add H2.unitH1 H.unitH1 hm cp.continuousOn fun x hx =>
    dens_add H.memLp (memLp_of_continuous hk) hx]
  ring

theorem wave_mean (b : ℝ) {N : ℕ} (hN : 0 < N) (he : Even N) :
    ∫ x in (0:ℝ)..1, prim (waveSlope b N) x = 0 := by
  have h1 := wave_bin (m := 1) b hN one_pos 0
  rw [ucell_eq] at h1
  simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_add, mul_zero, cos_zero, mul_one] at h1
  obtain ⟨r, hr⟩ := he
  have h2 : cos (π * N) = 1 := by
    rw [hr, show π * ((r + r : ℕ) : ℝ) = r * (2 * π) by push_cast; ring]
    exact cos_nat_mul_two_pi r
  rw [h2, sub_self, mul_zero] at h1
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [prim_wave] using h1

/-- $\log N/\sqrt N$ terms: the scale is far below $b^2=M^{-12}$. -/
theorem scale_five (M : ℕ) (hM : 0 < M) : scale (M ^ 5) = √(5 * log M / M) * (1 / (M:ℝ) ^ 12) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 ≤ log (M:ℝ) := log_nonneg h1
  rw [scale]
  push_cast
  rw [log_pow, show (M:ℝ) ^ 5 * ((5:ℕ) * log M) = (M ^ 3) ^ 2 * (5 * log M / M) by
    push_cast; field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

theorem low_stage (H : Good h) {δ : ℝ} (hδ : 0 < δ) : ∃ (k : ℝ → ℝ) (N n : ℕ), Stage h k δ N n ∧
    (Adm (fun t => h t + k t) → Low (fun t => h t + k t) δ N n) := by
  obtain ⟨C, hC, hB⟩ := rough_base H
  obtain ⟨D, hD, hX⟩ := cross_wave H
  have hA := H.energy
  set A := slopeEnergy h
  have tM : Tendsto (fun q : ℕ => (((2 * q : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have l1 : Tendsto (fun x : ℝ => √(5 * log x / x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have := (this.const_mul 5).sqrt
    simpa [mul_div_assoc] using this
  have l2 : Tendsto (fun x : ℝ => (1 / δ) * √(5 * log x / x) + 2 * C * (1 / √x) +
      4 * D * (1 / x ^ 4)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun x : ℝ => 1 / √x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have a2 : Tendsto (fun x : ℝ => 1 / x ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    simpa using ((l1.const_mul (1 / δ)).add (a1.const_mul (2 * C))).add (a2.const_mul (4 * D))
  have ev := (tM.eventually (l2.eventually_le_const (show (0:ℝ) < 1 / 16 by norm_num))).and
    ((tM.eventually_ge_atTop (1 / δ + A / δ + 4 / δ + 1)).and (eventually_ge_atTop 1))
  obtain ⟨q, e1, e2, e3⟩ := ev.exists
  set M := 2 * q with hM
  have hM0 : 0 < M := by omega
  have hM' : (0:ℝ) < M := by exact_mod_cast hM0
  have p1 : 0 < 1 / δ := by positivity
  have p2 : 0 < A / δ := by positivity
  have p3 : 0 < 4 / δ := by positivity
  have hM1 : (1:ℝ) ≤ M := by linarith
  set N := M ^ 5 with hNd
  have hN : 0 < N := by positivity
  have hNR : (N:ℝ) = (M:ℝ) ^ 5 := by rw [hNd]; push_cast; rfl
  have hMN : (M:ℝ) ≤ N := by rw [hNR]; exact le_self_pow₀ hM1 (by norm_num)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set b := 1 / (M:ℝ) ^ 6 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨waveSlope b N, N, size A N, ⟨lip_waveSlope b N, ?_, wave_mean b hN ?_, by linarith, ?_, ?_⟩,
    fun H2 m hw hne => ?_⟩
  · have k1 : b * (π * N) ≤ δ := by
      have : b * (π * N) = π / M := by rw [hNR, hb]; field_simp
      rw [this, div_le_iff₀ hM']
      have : 4 / δ ≤ M := by linarith
      rw [div_le_iff₀ hδ] at this
      linarith [pi_lt_four]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
      (f := fun x => waveSlope b N x ^ 2) (C := δ ^ 2) (by simp) fun x _ => by
        rw [Real.norm_eq_abs, abs_pow]
        gcongr
        rw [waveSlope, abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans k1
    simpa using (le_abs_self _).trans this
  · rw [hNd, hM]; exact Even.pow_of_ne_zero ⟨q, by ring⟩ (by norm_num)
  · exact Nat.ceil_pos.mpr (by positivity)
  · refine (size_near hA hN).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : A / δ ≤ N := by linarith
    rw [div_le_iff₀ hδ] at this
    nlinarith
  · have hc : Continuous (waveSlope b N) := by unfold waveSlope; fun_prop
    have hwN : Win N N := ⟨hN, by simp⟩
    rw [rough_add H hc H2 hN, rough_add H hc H2 hw.1]
    have ep : prim (waveSlope b N) = wave b N := funext (prim_wave b N)
    rw [ep, proj_wave_self b hN]
    have a1 := proj_wave_le b hN hw hne
    have a2 := (abs_le.mp (hB N N hN hwN)).2
    have a3 := (abs_le.mp (hB N m hN hw)).1
    have a4 := lead_ge hA hN (Nat.cast_pos.mpr hw.1 : (0:ℝ) < m)
    rw [lead_self hN] at a2
    have a5 := (abs_le.mp (hX b N N hb0.le hN hwN)).2
    have a6 := (abs_le.mp (hX b N m hb0.le hN hw)).1
    have b1 : scale N / δ + 2 * (C * (√N / N ^ 3)) + 4 * (D * (b / N ^ 2)) ≤ 1 / 16 * b ^ 2 := by
      have hs : √(N:ℝ) / N ^ 3 = 1 / √M * b ^ 2 := by
        have hss : √(M:ℝ) * √M = M := Real.mul_self_sqrt hM'.le
        rw [hNR, show (M:ℝ) ^ 5 = (M ^ 2) ^ 2 * M by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), hb]
        field_simp
        nlinarith
      rw [hNd, scale_five M hM0, ← hNd, hs]
      have e : b / (N:ℝ) ^ 2 = 1 / M ^ 4 * b ^ 2 := by rw [hNR, hb]; field_simp
      rw [e]
      have : 1 / (M:ℝ) ^ 12 = b ^ 2 := by rw [hb]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right e1 (sq_nonneg b)
      calc _ = _ := by ring
        _ ≤ _ := this
    have b2 : 121 / 50 * b ^ 2 / π ^ 2 + 1 / 16 * b ^ 2 ≤ 4 * b ^ 2 / π ^ 2 := by
      have h1 : π ^ 2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
      have h2 : b ^ 2 / 16 ≤ b ^ 2 / π ^ 2 := by gcongr
      have e1 : 121 / 50 * b ^ 2 / π ^ 2 = 121 / 50 * (b ^ 2 / π ^ 2) := by ring
      have e2 : 4 * b ^ 2 / π ^ 2 = 4 * (b ^ 2 / π ^ 2) := by ring
      have : 0 ≤ b ^ 2 / π ^ 2 := by positivity
      rw [e1, e2]; linarith
    linarith

end OracleCount.RegularSecond.Values
