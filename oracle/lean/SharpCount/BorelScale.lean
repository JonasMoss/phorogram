module

public import SharpCount.BorelLocal
public import SharpCount.Basic
public import H1Counts.Charge
public import H1Counts.Bound
public import GeneralPilot.Compact
public import GeneralPilot.Excess
import Mathlib.Tactic

/-! # Probability bounds for the contents

Rules for events of probability tending to one, the error scales, regular samples, and bounds for
the loss, the number of occupied bins and the near time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-! ### Events of probability tending to one -/

/-- It is enough to bound the outer measure of the failure set. -/
theorem WHP.of_bad {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (sampleLaw f n).real {X | ¬ P n X} ≤ δ) : WHP f P := by
  intro δ hδ
  filter_upwards [h δ hδ] with n hn
  refine ⟨(toMeasurable (sampleLaw f n) {X | ¬ P n X})ᶜ, (measurableSet_toMeasurable _ _).compl,
    ?_, fun X hX => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]; exact hn
  · by_contra hP
    exact hX (subset_toMeasurable _ _ hP)

theorem WHP.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : WHP f P) (hQ : WHP f Q) :
    WHP f fun n X => P n X ∧ Q n X := by
  intro δ hδ
  filter_upwards [hP (δ/2) (by linarith), hQ (δ/2) (by linarith)] with n h₁ h₂
  obtain ⟨E, hE, pE, hE'⟩ := h₁
  obtain ⟨F, hF, pF, hF'⟩ := h₂
  refine ⟨E ∩ F, hE.inter hF, ?_, fun X hX => ⟨hE' X hX.1, hF' X hX.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

theorem WHP.transfer {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : WHP f P)
    (h : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : WHP f Q := by
  intro δ hδ
  filter_upwards [hP δ hδ, h] with n ⟨E, hE, pE, hE'⟩ h2
  exact ⟨E, hE, pE, fun X hX => h2 X (hE' X hX)⟩

theorem WHP.of_ae {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ n, ∀ᵐ X ∂sampleLaw f n, P n X) :
    WHP f P := by
  refine WHP.of_bad fun δ hδ => Eventually.of_forall fun n => ?_
  have : sampleLaw f n {X | ¬ P n X} = 0 := ae_iff.mp (h n)
  rw [measureReal_def, this]
  exact hδ.le

/-- Finitely many events. -/
theorem WHP.ball {ι : Type*} (s : Finset ι) {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ i ∈ s, WHP f (P i)) : WHP f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact WHP.of_ae fun n => Eventually.of_forall fun X i hi => by simp at hi
  | insert i s _ ih =>
    refine ((h i (by simp)).and (ih fun j hj => h j (by simp [hj]))).transfer
      (Eventually.of_forall fun n X hX j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hX.1
    · exact hX.2 j hj

/-- The bound on a tight variable may be taken as fixed. -/
theorem WHP.of_tight {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {Q : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h1 : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ Q M n X} ≤ δ)
    (h2 : ∀ M : ℝ, 0 ≤ M → WHP f fun n X => Q M n X → P n X) (h : H1Density f) : WHP f P := by
  refine WHP.of_bad fun δ hδ => ?_
  obtain ⟨M, hM, h3⟩ := h1 (δ/2) (by linarith)
  filter_upwards [h3, h2 M hM (δ/2) (by linarith)] with n h4 ⟨E, _, pE, hE⟩
  have := sampleLaw_prob h n
  refine (measureReal_mono (s₂ := {X | ¬ Q M n X} ∪ Eᶜ) (fun X hX => ?_)
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (by linarith))
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hn
  exact hX (hE X hn.2 hn.1)

/-! ### Scales -/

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
theorem good_sample (h : H1Density f) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    WHP f fun n X => times (ext f) X ∉ BadSample n (slow n) k η := by
  obtain ⟨C, hC, hfix⟩ := failure_transfer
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
  refine ⟨(times (ext f) ⁻¹' BadSample n (slow n) k η)ᶜ, (h.dens.measurable_times n hm).compl, ?_,
    fun X hX => hX⟩
  rw [compl_compl, sampleLaw, ← h.law_ext]
  refine ((hfix h.dens n hn0 _ hm).trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans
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

/-! ### Loss, count and near time -/

/-- Markov's inequality, written for a bound of the mean by C R. -/
theorem markov_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ} {C R s : ℝ}
    (h0 : 0 ≤ᵐ[μ] V) (hi : Integrable V μ) (hV : ∫ X, V X ∂μ ≤ C*R) (hR : 0 < R) (hs : 0 < s) :
    μ.real {X | s*R ≤ V X} ≤ C/s := by
  have h := mul_meas_ge_le_integral_of_nonneg h0 hi (s*R)
  rw [le_div_iff₀ hs]
  refine le_of_mul_le_mul_right ?_ hR
  linarith

/-- The oracle loss and the counts have bounds of the right order, up to a fixed factor M. -/
def Budget (f : ℝ → ℝ) (M : ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop :=
  (n:ℝ)*oracleLoss f X ≤ M*cube n ∧ ∀ C, FreePartition C →
    (occupied X C : ℝ) ≤ M*cube n^2 + 24*cube n*(n*histLoss f X C)

theorem budget_tight (h : H1Density f) {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ¬ Budget f M n X} ≤ δ := by
  obtain ⟨C₁, hC₁, h1⟩ := oracle_risk h
  obtain ⟨C₂, hC₂, h2⟩ := h.dens.majorant
  let K := C₂ + 24*C₁
  have hK : 0 < C₁ + K := by positivity
  refine ⟨(C₁+K)/δ, by positivity, ?_⟩
  filter_upwards [cube_atTop.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hT hn
  have := sampleLaw_prob h n
  obtain ⟨hi, hm⟩ := h1 n hn
  obtain ⟨V, hVi, hVm, hV⟩ := h2 n (cube n) hT (cube_pow n).symm
  rw [h.law_ext] at hVi hVm hV
  have hT0 : 0 < cube n := by linarith
  set M := (C₁+K)/δ
  have hM : 0 < M := by positivity
  let L (X : Fin n → ℝ) := (n:ℝ)*oracleLoss f X
  let W (X : Fin n → ℝ) := V X + 24*cube n*L X
  have hL0 (X) : 0 ≤ L X := mul_nonneg (Nat.cast_nonneg n) (oracleLoss_nonneg f X)
  have hLi : Integrable L (sampleLaw f n) := hi.const_mul _
  have hLm : ∫ X, L X ∂sampleLaw f n ≤ C₁*cube n := by
    rw [integral_const_mul]
    rw [cube_sq] at hm
    calc (n:ℝ)*∫ X, oracleLoss f X ∂sampleLaw f n
        = cube n*(cube n^2*∫ X, oracleLoss f X ∂sampleLaw f n) := by
          nth_rw 1 [← cube_pow n]; ring
      _ ≤ cube n*C₁ := mul_le_mul_of_nonneg_left hm hT0.le
      _ = _ := mul_comm _ _
  have hWi : Integrable W (sampleLaw f n) := hVi.add (hLi.const_mul _)
  have hWm : ∫ X, W X ∂sampleLaw f n ≤ K*cube n^2 := by
    have e : ∫ X, W X ∂sampleLaw f n = ∫ X, V X ∂sampleLaw f n +
        24*cube n*∫ X, L X ∂sampleLaw f n := by
      rw [← integral_const_mul]; exact integral_add hVi (hLi.const_mul _)
    rw [e]
    have := mul_le_mul_of_nonneg_left hLm (by positivity : 0 ≤ 24*cube n)
    have hVm' : ∫ X, V X ∂sampleLaw f n ≤ C₂*cube n^2 := hVm
    simp only [K]; linarith
  -- all counts are nonnegative, so W is
  have hW0 : 0 ≤ᵐ[sampleLaw f n] W := by
    filter_upwards [hV] with X hX
    have hc : (0:ℝ) < 24*cube n*n := by positivity
    have h3 : -V X/(24*cube n*n) ≤ oracleLoss f X := by
      have : Nonempty {C : Bins // FreePartition C} := 
        ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
      refine le_ciInf fun C => ?_
      have := hX _ C.1 C.2
      rw [histLoss_ext] at this
      rw [div_le_iff₀ hc]
      have h0 : (0:ℝ) ≤ occupied X C.1 := by positivity
      linarith
    rw [div_le_iff₀ hc] at h3
    simp only [W, L, Pi.zero_apply]; linarith
  have p1 := markov_scale (Eventually.of_forall hL0) hLi hLm hT0 hM
  have p2 := markov_scale hW0 hWi hWm (by positivity : 0 < cube n^2) hM
  have p3 : (sampleLaw f n).real {X | ¬ ∀ allowed P, PartitionOn allowed P →
      (occupied X P:ℝ) ≤ V X + 24*cube n*((n:ℝ)*histLoss (ext f) X P)} = 0 := by
    rw [measureReal_def, ae_iff.mp hV]; rfl
  refine (measureReal_mono (s₂ := ({X | M*cube n ≤ L X} ∪ {X | M*cube n^2 ≤ W X}) ∪
    {X | ¬ ∀ allowed P, PartitionOn allowed P →
      (occupied X P:ℝ) ≤ V X + 24*cube n*((n:ℝ)*histLoss (ext f) X P)}) (fun X hX => ?_)
    (measure_ne_top _ _)).trans ?_
  · by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    refine hX ⟨c1.le, fun C hC => ?_⟩
    have := c3 _ C hC
    rw [histLoss_ext] at this
    have h4 : 0 ≤ 24*cube n*L X := mul_nonneg (by positivity) (hL0 X)
    simp only [W] at c2
    linarith
  · refine (measureReal_union_le _ _).trans ?_
    rw [p3, add_zero]
    refine (measureReal_union_le _ _).trans ((add_le_add p1 p2).trans_eq ?_)
    rw [← add_div]; simp only [M]; field_simp

/-- **Near time** of all curves with energy at most M T, for samples from f. -/
theorem near_budget (h : H1Density f) {M : ℝ} (hM : 0 ≤ M) : WHP f fun n X =>
    ∀ v, HasEnergyOn v 0 1 (M*cube n) → ∀ ρ, 1 ≤ ρ →
      (n:ℝ)*volume.real (nearTimes (times (ext f) X) v 0 1 ρ) ≤ slow n*cube n^2*ρ := by
  obtain ⟨C, hC, h1⟩ := near_time_majorant M hM
  refine WHP.of_bad fun δ hδ => ?_
  filter_upwards [cube_atTop.eventually_ge_atTop 2,
    slow_real_atTop.eventually_ge_atTop (C/δ+1)] with n hT hq
  have := sampleLaw_prob h n
  have hT0 : 0 < cube n := by linarith
  have hq0 : (0:ℝ) < slow n := lt_of_lt_of_le (by positivity) hq
  obtain ⟨U, hUm, hU0, hUi, hUe, hU⟩ := h1 n (cube n) hT (cube_pow n).symm (fun _ => M*cube n)
    measurable_const (fun _ => by positivity) (integrable_const _) (by simp)
  have p1 := markov_scale (Eventually.of_forall hU0) hUi hUe (by positivity : 0 < cube n^2) hq0
  have hrec := h.dens.recode_law n
  rw [h.law_ext] at hrec
  have p2 : (sampleLaw f n).real (recode (ext f) ⁻¹' {X | (slow n:ℝ)*cube n^2 ≤ U X}) ≤ δ := by
    rw [hrec.measureReal_preimage (measurableSet_le measurable_const hUm).nullMeasurableSet]
    refine p1.trans ?_
    rw [div_le_iff₀ hq0]
    have : δ*(C/δ) = C := by field_simp
    nlinarith
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  have hae := (hrec.quasiMeasurePreserving.ae hU).and hreg
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) p2
  filter_upwards [hae] with X ⟨h2, h3⟩ hbad
  by_contra hc
  refine hbad fun v hv ρ hρ => ?_
  have := h2 v hv ρ hρ
  rw [recode_times h3] at this
  exact this.trans (mul_le_mul_of_nonneg_right (not_le.mp hc).le (by linarith))

end OracleCount.SharpCount
