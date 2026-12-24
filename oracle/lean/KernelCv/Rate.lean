module

public import KernelCv.Select
public import KernelCv.Schur
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The risk of the cross-validated estimate

`cv_rate` assumes for each width b a kernel with column norm D₀/b and squared bias b² ρ(b), where
ρ(b) → 0. Then the estimate selected by cross-validation has risk o(n^{-2/3}). The speed of ρ does
not enter the rule. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot

variable {μ P : Measure ℝ} {φ : ℝ → ℝ} {F A D D₀ : ℝ} {K : ℝ → ℝ → ℝ}

theorem KerSetup.mono (h : KerSetup μ P φ F A D K) {D' : ℝ} (hD : D ≤ D') :
    KerSetup μ P φ F A D' K :=
  { h with col := h.col.mono fun _ ht => ht.trans hD }

/-- Nonnegative kernels with row and column integrals at most 1. -/
theorem KerSetup.of_schur [SFinite μ] (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (hF : ∀ x, φ x ≤ F)
    (h2 : MemLp φ 2 μ) (hP : P = μ.withDensity fun x => ENNReal.ofReal (φ x))
    (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x t, 0 ≤ K x t)
    (hr : ∀ x, ∫⁻ t, ENNReal.ofReal (K x t) ∂μ ≤ 1)
    (hc : ∀ t, ∫⁻ x, ENNReal.ofReal (K x t) ∂μ ≤ 1)
    (h3 : ∀ t, MemLp (fun x => K x t) 2 μ) (h4 : ∀ t, ∫ x, K x t ^ 2 ∂μ ≤ D) :
    KerSetup μ P φ F 1 D K where
  dens_meas := hm
  dens_nonneg := h0
  dens_le := hF
  dens_memLp := h2
  law := hP
  A_nonneg := zero_le_one
  meas := hK
  op := by rw [one_mul]; exact (schur_bound hK hK0 hr hc hm h2).2
  adj u hu hu2 := by
    rw [one_mul]
    exact schur_bound (K := fun t x => K x t) (hK.comp measurable_swap) (fun t x => hK0 x t)
      hc hr hu hu2
  col_memLp := ae_of_all _ h3
  col := ae_of_all _ h4

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

/-- Every candidate is at least 1/n. -/
theorem inv_width_le {n : ℕ} (hn : 1 ≤ n) (j : Fin (levels n)) : (width j)⁻¹ ≤ n := by
  have h1 : 2 ^ (j:ℕ) ≤ n := (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.2)).trans
    (Nat.pow_log_le_self 2 (by omega))
  have h2 : (width j)⁻¹ = ((2 ^ (j:ℕ) : ℕ) : ℝ) := by
    rw [width, ← inv_pow]; push_cast; norm_num
  rw [h2]; exact_mod_cast h1

/-- Between y/2 and y there is a candidate. -/
theorem exists_width {n : ℕ} {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hn : 2 / y ≤ n) :
    ∃ j : Fin (levels n), y / 2 ≤ width j ∧ width j ≤ y := by
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (one_le_inv_iff₀.mpr ⟨hy, hy1⟩) one_lt_two
  have h3 : (2:ℝ) ^ (m+1) ≤ 2 / y := by rw [pow_succ, div_eq_mul_inv]; linarith
  have h4 : 2 ^ (m+1) ≤ n := by exact_mod_cast h3.trans hn
  have h5 : width (m+1) = ((2:ℝ) ^ (m+1))⁻¹ := by rw [width, one_div, inv_pow]
  refine ⟨⟨m+1, Nat.lt_succ_iff.mpr (Nat.le_log_of_pow_le (by norm_num) h4)⟩, ?_, ?_⟩
  · change _ ≤ width (m+1)
    rw [h5, le_inv_comm₀ (by positivity) (by positivity), inv_div]
    exact h3
  · change width (m+1) ≤ _
    rw [h5]
    exact inv_le_of_inv_le₀ hy h2.le

theorem levels_small : Tendsto (fun n : ℕ => (levels n : ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x^(1/3:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (x^(1/3:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))
  have h3 := ((h1.div_const (Real.log 2)).add h2).comp tendsto_natCast_atTop_atTop
  rw [zero_div, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
    ((eventually_ge_atTop 1).mono fun n hn => ?_) h3
  have h4 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have h5 := Real.natFloor_logb_natCast 2 n
    rw [← h5]
    exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  simp only [Function.comp_apply]
  have h5 : Real.log n / (n:ℝ)^(1/3:ℝ) / Real.log 2 + ((n:ℝ)^(1/3:ℝ))⁻¹ =
      (Real.logb 2 n + 1) / (n:ℝ)^(1/3:ℝ) := by rw [Real.logb]; ring
  rw [h5, levels]
  push_cast
  gcongr

/-- **The risk of the selected estimate is o(n^{-2/3}).** -/
theorem cv_rate [SFinite μ] [IsProbabilityMeasure P] {K : ℝ → ℝ → ℝ → ℝ} (hD : 0 ≤ D₀)
    (hK : ∀ b, 0 < b → KerSetup μ P φ F A (D₀ / b) (K b)) {ρ : ℝ → ℝ} (hρ0 : ∀ b, 0 ≤ ρ b)
    (hρ : Tendsto ρ (𝓝 0) (𝓝 0))
    (hb : ∀ b, 0 < b → ∫ x, (cen P (K b) x - φ x) ^ 2 ∂μ ≤ b ^ 2 * ρ b)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)} (hs : ∀ n, CvSelect μ K n (s n)) :
    (∀ n, 2 ≤ n → Integrable (fun X => ∫ x, (cvPilot K n (s n) X x - φ x) ^ 2 ∂μ)
      (Measure.pi fun _ : Fin n => P)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (cvPilot K n (s n) X x - φ x) ^ 2 ∂μ)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcv⟩ := cv_setup (μ := μ) (P := P) (φ := φ) (F := F) A D₀
  have hne (n : ℕ) : Nonempty (Fin (levels n)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have hset {n : ℕ} (hn : 2 ≤ n) (j : Fin (levels n)) :
      KerSetup μ P φ F A (D₀ * n) (K (width j)) := by
    refine (hK _ (width_pos j)).mono ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_width_le (by omega) j) hD
  have hcv' (n : ℕ) (hn : 2 ≤ n) := hcv n hn (fun j : Fin (levels n) => K (width j)) (hset hn)
    (s n) (hs n).meas (hs n).min
  refine ⟨fun n hn => (hcv' n hn).1, ?_⟩
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (mul_nonneg (by positivity) (integral_nonneg fun X => integral_nonneg fun _ => sq_nonneg _)),
    fun ε hε => ?_⟩
  -- The comparison width is about M n^{-1/3}, with M fixed and large.
  let M : ℝ := 2 + 24 * D₀ / ε
  have hM : 2 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 < M := by linarith
  have hM1 : 8 * D₀ / M < ε / 3 := by
    rw [div_lt_div_iff₀ hM0 (by norm_num)]
    have : ε * M = 2 * ε + 24 * D₀ := by simp only [M]; field_simp
    linarith
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨δ, hδ, hρδ⟩ := Metric.eventually_nhds_iff.mp
    (hρ.eventually_lt_const (show 0 < ε / (12 * M ^ 2) by positivity))
  have hl := (levels_small.const_mul C)
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop 2, hT.eventually_gt_atTop (M / δ),
    hT.eventually_ge_atTop M, hl.eventually_lt_const (show 0 < ε / 3 by positivity)]
    with n hn h1 h2 h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by positivity
  have hT2 : (n:ℝ)^(2/3:ℝ) = T ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT3 : (n:ℝ) = T ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hTn : T ≤ n := by
    calc T ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  obtain ⟨j, hj1, hj2⟩ := exists_width (n := n) (y := M / T) (by positivity)
    ((div_le_one hT0).mpr h2) (by
      refine le_trans ?_ hTn
      rw [div_div_eq_mul_div, div_le_iff₀ hM0]
      nlinarith)
  set b := width j
  have hb0 : 0 < b := width_pos j
  have hbd : ρ b < ε / (12 * M ^ 2) := by
    refine hρδ ?_
    rw [Real.dist_0_eq_abs, abs_of_pos hb0]
    refine hj2.trans_lt ?_
    rw [div_lt_comm₀ hT0 hδ]; exact h1
  have hk := (hcv' n hn).2 j
  rw [Fintype.card_fin] at hk
  have hr : genRisk μ P φ (K b) n ≤ b ^ 2 * ρ b + D₀ / b / n := by
    have := (hK b hb0).colVar_le
    exact add_le_add (hb b hb0) (by gcongr)
  have e1 : T ^ 2 * (b ^ 2 * ρ b) ≤ ε / 12 := by
    have h4 : T * b ≤ M := by rw [le_div_iff₀ hT0] at hj2; linarith
    calc T ^ 2 * (b ^ 2 * ρ b) = (T * b) ^ 2 * ρ b := by ring
      _ ≤ M ^ 2 * (ε / (12 * M ^ 2)) := by have := hρ0 b; gcongr
      _ = _ := by field_simp
  have e2 : T ^ 2 * (D₀ / b / n) ≤ 2 * D₀ / M := by
    have h4 : T ^ 2 * (D₀ / b / n) = D₀ / (T * b) := by rw [hT3]; field_simp
    have h5 : M / 2 ≤ T * b := by rw [div_div, div_le_iff₀ (by positivity)] at hj1; linarith
    rw [h4]
    calc _ ≤ D₀ / (M / 2) := by gcongr
      _ = _ := by field_simp
  have e3 : T ^ 2 * (C * (levels n) / n) = C * (levels n / T) := by rw [hT3]; field_simp
  have h6 : T ^ 2 * ∫ X, genLoss μ φ (K (width (s n X))) X ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * (T ^ 2 * (b ^ 2 * ρ b) + T ^ 2 * (D₀ / b / n)) + T ^ 2 * (C * (levels n) / n) := by
    calc _ ≤ T ^ 2 * (4 * (b ^ 2 * ρ b + D₀ / b / n) + C * (levels n) / n) := by
          refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
          gcongr
      _ = _ := by ring
  rw [hT2]
  refine lt_of_le_of_lt h6 ?_
  rw [e3]
  have e4 : 8 * D₀ / M = 4 * (2 * D₀ / M) := by ring
  linarith

end OracleCount.KernelCv
