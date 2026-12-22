module

public import BorelCounts.SampleCharge
public import BorelCounts.TubeTime
public import Count.BlockFrequency
public import Count.Comparator
import Mathlib.Tactic

/-! **The Borel law.** For `f(x) = 1/2 + x`, the proportion of occupied bins with `k`
observations tends to `e^{-k} k^{k-1} / k!` in probability, uniformly over all minimizers. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

theorem WithHighProbability.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (hP : WithHighProbability P) (hQ : WithHighProbability Q) :
    WithHighProbability fun n X => P n X ∧ Q n X := by
  intro δ hδ
  filter_upwards [hP (δ / 2) (by linarith), hQ (δ / 2) (by linarith)] with n h₁ h₂
  obtain ⟨E, hE, pE, hE'⟩ := h₁
  obtain ⟨F, hF, pF, hF'⟩ := h₂
  refine ⟨E ∩ F, hE.inter hF, ?_, fun X hX => ⟨hE' X hX.1, hF' X hX.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- The scale `n^{1/3}`. -/
def cube (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

/-- A slowly growing error scale, with `q^64 ≤ n^{1/3}`. -/
def slow (n : ℕ) : ℕ := ⌊cube n ^ (1 / 64 : ℝ)⌋₊

theorem cube_pow (n : ℕ) : cube n ^ 3 = n := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem cube_sq (n : ℕ) : (n : ℝ) ^ (2 / 3 : ℝ) = cube n ^ 2 := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem cube_nonneg (n : ℕ) : 0 ≤ cube n := by unfold cube; positivity

theorem cube_atTop : Tendsto cube atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

theorem slow_atTop : Tendsto slow atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp cube_atTop)

theorem slow_real_atTop : Tendsto (fun n => (slow n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp slow_atTop

theorem root_pow (n : ℕ) : (cube n ^ (1 / 64 : ℝ)) ^ 64 = cube n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (cube_nonneg n)]; norm_num

theorem slow_pow_le (n : ℕ) : (slow n : ℝ) ^ 64 ≤ cube n := by
  have h : (slow n : ℝ) ≤ cube n ^ (1 / 64 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (cube_nonneg n) _)
  exact (pow_le_pow_left₀ (by positivity) h 64).trans_eq (root_pow n)

theorem le_slow_pow {n : ℕ} (h : 1 ≤ slow n) : (n : ℝ) ≤ (2 * slow n : ℝ) ^ 192 := by
  have h₁ : cube n ^ (1 / 64 : ℝ) ≤ 2 * slow n := by
    have h₂ := (Nat.lt_floor_add_one (cube n ^ (1 / 64 : ℝ))).le
    have h₃ : (1 : ℝ) ≤ slow n := by exact_mod_cast h
    change cube n ^ (1 / 64 : ℝ) ≤ (slow n : ℝ) + 1 at h₂
    linarith
  have h₂ := pow_le_pow_left₀ (Real.rpow_nonneg (cube_nonneg n) _) h₁ 64
  rw [root_pow] at h₂
  calc (n : ℝ) = cube n ^ 3 := (cube_pow n).symm
    _ ≤ ((2 * slow n : ℝ) ^ 64) ^ 3 := pow_le_pow_left₀ (cube_nonneg n) h₂ 3
    _ = _ := by rw [← pow_mul]

set_option exponentiation.threshold 500 in
/-- All blocks, levels and starts are regular with high probability. -/
theorem good_sample {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    WithHighProbability fun n X => sampleTimes n X ∉ BadSample n (slow n) k η := by
  obtain ⟨C, hC, hfix⟩ := fixed_sample_failure
  let K : ℝ := C * (8 * Real.exp 12) * (2 ^ 192 * (2 * 2 ^ 192) * 8) * (4 / η) ^ 408
  have hlim : Tendsto (fun n => K * ((η / 4 * slow n) ^ 408 * Real.exp (-(η / 4 * slow n))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 408).comp
      (slow_real_atTop.const_mul_atTop (by positivity : 0 < η / 4))
    simpa using h.const_mul K
  intro δ hδ
  filter_upwards [hlim.eventually_le_const hδ, slow_atTop.eventually_ge_atTop (k + 1),
    eventually_gt_atTop 0] with n hn hq hn0
  have hq1 : 1 ≤ slow n := by omega
  have hq' : (1 : ℝ) ≤ slow n := by exact_mod_cast hq1
  have hkq : k < slow n ^ 8 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by norm_num) _)
  obtain ⟨hm, hp⟩ := badSample_prob hn0 hq1 hk hkq hη hη1
  refine ⟨(sampleTimes n ⁻¹' BadSample n (slow n) k η)ᶜ, (measurable_sampleTimes n hm).compl, ?_,
    fun X hX => hX⟩
  rw [compl_compl]
  refine ((hfix n hn0 _ hm).trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans
    (le_trans ?_ hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN := le_slow_pow hq1
  set q := (slow n : ℝ)
  set e := Real.exp (-(η / 4 * q))
  have he : 0 < e := Real.exp_pos _
  have hs : √(n : ℝ) ≤ (2 * q) ^ 192 :=
    ((Real.sqrt_le_left (by linarith)).mpr (by nlinarith)).trans hN
  have hn2 : (n : ℝ) + 1 ≤ 2 * (2 * q) ^ 192 := by linarith
  have hq8 : (q ^ 8 + 1) ^ 3 ≤ (2 * q ^ 8) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ (n := 8) hq']) 3
  have hq0 : 0 < q := by linarith
  calc C * √(n : ℝ) * (8 * Real.exp 12 * (n + 1) * (q ^ 8 + 1) ^ 3 * e)
      = C * (8 * Real.exp 12) * (√(n : ℝ) * (n + 1) * (q ^ 8 + 1) ^ 3) * e := by ring
    _ ≤ C * (8 * Real.exp 12) * ((2 * q) ^ 192 * (2 * (2 * q) ^ 192) * (2 * q ^ 8) ^ 3) * e := by
        gcongr
    _ = C * (8 * Real.exp 12) * (2 ^ 192 * (2 * 2 ^ 192) * 8) * q ^ 408 * e := by
        rw [mul_pow, mul_pow]; ring
    _ = _ := by
        have : q ^ 408 = (4 / η) ^ 408 * (η / 4 * q) ^ 408 := by
          rw [← mul_pow]; congr 1; field_simp
        rw [this]; simp only [K]; ring

/-- Energy and near time of all marked minimizers. -/
theorem minimizer_budgets : WithHighProbability fun n X => ∀ σ B, MarkedMin density X σ B →
    HasEnergyOn (markedDev X σ B) 0 1 (slow n * cube n) ∧
    ∀ r, 1 ≤ r → (n : ℝ) * volume.real (nearTimes (sampleTimes n X) (markedDev X σ B) 0 1 r) ≤
      slow n * cube n ^ 2 * r := by
  obtain ⟨A, hA, hcomp⟩ := common_comparator
  obtain ⟨C, hC, hnear⟩ := near_time_majorant (2 * A) (by linarith)
  intro δ hδ
  filter_upwards [cube_atTop.eventually_ge_atTop 16,
    slow_real_atTop.eventually_ge_atTop (2 * (2 * A) / δ + 2 * C / δ + 1)] with n hT hq
  have hT0 : 0 < cube n := by linarith
  have hq0 : (0 : ℝ) < slow n := lt_of_lt_of_le (by positivity) hq
  obtain ⟨D, hDm, hD0, hDi, hDe, hD⟩ := hcomp n (cube n) hT (cube_pow n).symm
  have hDe' : ∫ X, 2 * D X ∂iidLaw linearLaw n ≤ 2 * A * cube n := by
    rw [integral_const_mul]; linarith
  obtain ⟨U, hUm, hU0, hUi, hUe, hU⟩ := hnear n (cube n) (by linarith) (cube_pow n).symm
    (fun X => 2 * D X) (hDm.const_mul 2) (fun X => by linarith [hD0 X]) (hDi.const_mul 2) hDe'
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.and hU))
  let E₁ := {X | (slow n : ℝ) * cube n ≤ 2 * D X}
  let E₂ := {X | (slow n : ℝ) * cube n ^ 2 ≤ U X}
  have p₁ : (iidLaw linearLaw n).real E₁ ≤ δ / 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw linearLaw n)
      (Eventually.of_forall fun X => (by linarith [hD0 X] : 0 ≤ 2 * D X)) (hDi.const_mul 2)
      (slow n * cube n)
    have h₁ : (slow n : ℝ) * (iidLaw linearLaw n).real E₁ ≤ 2 * A := by
      refine le_of_mul_le_mul_right ?_ hT0
      linarith [h.trans hDe']
    have h₂ : 2 * A ≤ δ / 2 * slow n := by
      have : δ / 2 * (2 * (2 * A) / δ) = 2 * A := by field_simp
      have h₃ : 2 * (2 * A) / δ ≤ slow n := by
        linarith [(by positivity : 0 ≤ 2 * C / δ)]
      nlinarith
    exact le_of_mul_le_mul_left (by linarith) hq0
  have p₂ : (iidLaw linearLaw n).real E₂ ≤ δ / 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw linearLaw n)
      (Eventually.of_forall hU0) hUi (slow n * cube n ^ 2)
    have h₁ : (slow n : ℝ) * (iidLaw linearLaw n).real E₂ ≤ C := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hT0 2)
      linarith [h.trans hUe]
    have h₂ : C ≤ δ / 2 * slow n := by
      have : δ / 2 * (2 * C / δ) = C := by field_simp
      have h₃ : 2 * C / δ ≤ slow n := by
        linarith [(by positivity : 0 ≤ 2 * (2 * A) / δ)]
      nlinarith
    exact le_of_mul_le_mul_left (by linarith) hq0
  refine ⟨((E₁ ∪ E₂) ∪ Z)ᶜ, (((measurableSet_le measurable_const (hDm.const_mul 2)).union
    (measurableSet_le measurable_const hUm)).union hZm).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    have : (iidLaw linearLaw n).real Z = 0 := by simp [measureReal_def, hZ0]
    rw [this, add_zero]
    exact (measureReal_union_le _ _).trans (by linarith)
  · intro X hX σ B hB
    simp only [mem_compl_iff, mem_union, not_or] at hX
    obtain ⟨⟨hX₁, hX₂⟩, hX₃⟩ := hX
    have hX₁ : 2 * D X < slow n * cube n := not_le.mp hX₁
    have hX₂ : U X < slow n * cube n ^ 2 := not_le.mp hX₂
    have hae := not_not.mp fun h => hX₃ (hZ h)
    obtain ⟨G, hG⟩ := exists_nat_ge (4 * cube n)
    obtain ⟨P, hP, hPD⟩ := hae.1 G hG
    have hloss : markedLoss density X σ B ≤ totalLoss X P := hB.best P hP.free
    have hE := (markedDev_energy (X := X) (σ := σ) hB.valid hT0 (cube_pow n).symm).mono
      (E' := 2 * D X) le_rfl le_rfl (by
        have := mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        linarith)
    refine ⟨hE.mono le_rfl le_rfl hX₁.le, fun r hr => (hae.2 _ hE r hr).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hX₂.le (by linarith)

/-- Marked minimizers have at least order `n^{2/3}` occupied bins. -/
theorem marked_lower : ∃ c : ℝ, 0 < c ∧ WithHighProbability fun n X =>
    ∀ σ B, MarkedMin density X σ B → c * cube n ^ 2 ≤ markedOccupied X σ B := by
  obtain ⟨D, c, _, hc, h⟩ := occupied_lower
  refine ⟨c, hc, h.transfer ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X _ _ hX σ B hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, hs⟩ := hB.approx density_squareInt (τ := c / (n : ℝ) ^ 3) (by positivity)
  have := hX.2 C ⟨hC.1, hC.2⟩
  rwa [hs.1, cube_sq] at this

/-- **Borel law.** With probability tending to one, every minimizer has the proportion
`p_k = e^{-k} k^{k-1}/k!` of occupied bins with `k` observations, up to `ε`. Minimizers are
taken in the closure of the partitions, where the infimum is attained. -/
theorem borel_law {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability fun _ X => ∀ σ B, MarkedMin density X σ B →
      |(markedSize X σ B k : ℝ) - borelMass k * markedOccupied X σ B| ≤
        ε * markedOccupied X σ B := by
  obtain ⟨c, hc, hlow⟩ := marked_lower
  set η := min (ε / 2) 1
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε / 2 := min_le_left _ _
  refine ((good_sample hk hη hη1).and (minimizer_budgets.and hlow)).transfer ?_
  filter_upwards [eventually_gt_atTop 0, slow_atTop.eventually_ge_atTop 2,
    slow_real_atTop.eventually_ge_atTop (138 / (ε * c)),
    cube_atTop.eventually_ge_atTop 1] with n hn hq hqc hT X hX _ hgood σ B hB
  obtain ⟨hg, hb, hl⟩ := hgood
  obtain ⟨hE, hU⟩ := hb σ B hB
  have hm := hl σ B hB
  have hdev := hB.size_deviation hn hX hk hη.le hη1 hq hg hE hU
  have hq' : (2 : ℝ) ≤ slow n := by exact_mod_cast hq
  have hq64 := slow_pow_le n
  set q := (slow n : ℝ)
  set T := cube n
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hT2 : T ≤ T ^ 2 := le_self_pow₀ hT (by norm_num)
  have e₁ : 9 * q ^ 8 ≤ 9 * (T ^ 2 / q) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_div_iff₀ hq0, ← pow_succ]
    exact ((pow_le_pow_right₀ hq1 (by norm_num)).trans hq64).trans hT2
  have e₂ : 5 * q ^ 32 * (q * T) ≤ 5 * (T ^ 2 / q) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_div_iff₀ hq0]
    calc q ^ 32 * (q * T) * q = q ^ 34 * T := by ring
      _ ≤ T * T := mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ hq1 (by norm_num)).trans hq64) (by linarith)
      _ = _ := by ring
  have e₃ : 55 * (q * T ^ 2) / q ^ 2 = 55 * (T ^ 2 / q) := by field_simp
  have e₄ : 69 * (T ^ 2 / q) ≤ ε / 2 * (c * T ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at hqc
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    nlinarith [sq_nonneg T]
  have hm0 : (0 : ℝ) ≤ markedOccupied X σ B := by positivity
  have e₅ := mul_le_mul_of_nonneg_right hηε hm0
  have e₆ := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ ε / 2)
  rw [e₃] at hdev
  linarith

end OracleCount
