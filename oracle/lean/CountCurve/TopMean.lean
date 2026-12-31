import CountCurve.TopLoss

/-! # The mean loss of all fits with nearly the largest number of bins -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

theorem packed_ge (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) : 1 ≤ packedLoss f c := by
  have : 0 ≤ ∫ x in (0:ℝ)..1, (deriv f x)^2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  unfold packedLoss
  have := mul_nonneg (show 0 ≤ c^3/12 by positivity) this
  linarith

/-- **The mean loss of a fit with nearly the largest number of bins** is close to
(1 + c³/12 ∫ f'^2)/(n w), the loss of equal bins of width w. -/
theorem top_mean (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ →
      n*w n*τ ≤ κ → ∀ k : Numbers (w n), 1-ρ ≤ k*w n →
        |n*w n*∫ X, listLoss f d k X ∂sampleLaw f n - packedLoss f c| ≤ ε := by
  obtain ⟨ρ, hρ, hρ2, H⟩ := top_loss h hne hc hw (half_pos hε)
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  have hp : 0 < packedLoss f c := zero_lt_one.trans_le (packed_ge f hc)
  let Λ := c^3+1
  have hΛ : 0 < Λ := by positivity
  let A := C*(1+4*Λ)
  have hA : 0 < A := by positivity
  let s := ε/(8*(C+1))
  have hs : 0 < s := by positivity
  let M := A^2/(4*s) + packedLoss f c
  have hM : 0 < M := by positivity
  obtain ⟨κ, hκ, H⟩ := H (ε/4/M) (by positivity)
  refine ⟨ρ, min κ 1, hρ, by positivity, ?_⟩
  filter_upwards [H, width_window hc (show 0 < min w₀ (1/2) by positivity) hw,
    (cube_limit hw).eventually (gt_mem_nhds (show c^3 < Λ from lt_add_one _))]
    with n hbad hn hcub τ d hd hτ0 hτ k hk
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨t1, t2⟩ := le_min_iff.mp hτ
  have hB := hbad τ d hd hτ0 t1
  have hcub' : n*w n*w n^2 ≤ Λ := by
    have e : (n:ℝ)*w n*w n^2 = n*w n^3 := by ring
    rw [e]; exact hcub.le
  have hs' : Scale n (w n) τ Λ := ⟨hpos, w2, hone, hτ0, t2, hcub'⟩
  obtain ⟨R, Z, H⟩ := hctl n n2 (w n) hpos w1 hone
  have := sampleLaw_prob h.h1 n
  obtain ⟨-, i2, -, e2⟩ := env_moments H h.h1 hC hs'
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  have hL := H.loss_int h.h1 hpos hC hd k
  let B := lossBad f d (fun _ => packedLoss f c) (fun k => k*w n) (1-ρ) (ε/2)
  have hBm : MeasurableSet B := lossBad_meas h.h1 hpos hd _ _ _ _
  have iB : Integrable (B.indicator fun _ => M) (sampleLaw f n) :=
    (integrable_const M).indicator hBm
  have iY : Integrable (fun X => n*w n*listLoss f d k X - packedLoss f c) (sampleLaw f n) :=
    (hL.const_mul _).sub (integrable_const _)
  have pt : ∀ᵐ X ∂sampleLaw f n, |n*w n*listLoss f d k X - packedLoss f c| ≤
      ε/2 + s*env (w n) Z X^2 + B.indicator (fun _ => M) X := by
    filter_upwards [H.loss_le h.h1 hpos hC hd] with X hX
    have hq : 0 ≤ s*env (w n) Z X^2 := mul_nonneg hs.le (sq_nonneg _)
    by_cases hXB : X ∈ B
    · rw [indicator_of_mem hXB]
      have l0 : 0 ≤ n*w n*listLoss f d k X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
      have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
      have k1 : 1/((k:ℕ):ℝ)^2 ≤ 4*w n^2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1/2 ≤ (k:ℕ)*w n := by linarith
        have := pow_le_pow_left₀ (by norm_num) this 2
        rw [mul_pow] at this
        linarith
      have z0 : 0 ≤ n*w n*Z X := mul_nonneg hs0.le (H.nonneg X)
      have l1 : n*w n*listLoss f d k X ≤ A*env (w n) Z X := by
        have q1 := mul_le_mul_of_nonneg_left (hX k) hs0.le
        have q2 := mul_le_mul_of_nonneg_left k1 hs0.le
        have q3 : n*w n*τ + n*w n*Z X + n*w n*(1/((k:ℕ):ℝ)^2) ≤ (1+4*Λ)*(n*w n*Z X+1) := by
          have := mul_nonneg hΛ.le z0
          linarith
        have q4 := mul_le_mul_of_nonneg_left q3 hC.le
        simp only [A, env]
        linarith
      have l2 : A*env (w n) Z X ≤ s*env (w n) Z X^2 + A^2/(4*s) := by
        have q : s*env (w n) Z X^2 + A^2/(4*s) - A*env (w n) Z X =
            (2*s*env (w n) Z X - A)^2/(4*s) := by field_simp; ring
        have := div_nonneg (sq_nonneg (2*s*env (w n) Z X - A)) (show 0 ≤ 4*s by positivity)
        linarith
      simp only [M]
      have : 0 ≤ A^2/(4*s) := by positivity
      rw [abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem hXB, add_zero]
      have : |n*w n*listLoss f d k X - packedLoss f c| ≤ ε/2 := by
        by_contra hlt; exact hXB ⟨k, hk, not_le.mp hlt⟩
      linarith
  have e : n*w n*∫ X, listLoss f d k X ∂sampleLaw f n - packedLoss f c =
      ∫ X, (n*w n*listLoss f d k X - packedLoss f c) ∂sampleLaw f n := by
    rw [integral_sub (hL.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [e]
  have i3 : Integrable (fun X => ε/2 + s*env (w n) Z X^2) (sampleLaw f n) :=
    (integrable_const _).add (i2.const_mul s)
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae iY.abs (i3.add iB) pt).trans ?_)
  have e3 : ∫ X, (ε/2 + s*env (w n) Z X^2 + B.indicator (fun _ => M) X) ∂sampleLaw f n =
      ε/2 + s*∫ X, env (w n) Z X^2 ∂sampleLaw f n + (sampleLaw f n).real B*M := by
    rw [integral_add i3 iB, integral_add (integrable_const _) (i2.const_mul s),
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_indicator_const _ hBm,
      smul_eq_mul]
  refine (le_of_eq e3).trans ?_
  have r1 : s*∫ X, env (w n) Z X^2 ∂sampleLaw f n ≤ ε/4 :=
    (mul_le_mul_of_nonneg_left e2 hs.le).trans (le_of_eq (by simp only [s]; field_simp; ring))
  have r2 : (sampleLaw f n).real B*M ≤ ε/4 := by
    have := mul_le_mul_of_nonneg_right hB hM.le
    rwa [div_mul_cancel₀ _ hM.ne'] at this
  linarith

end OracleCount.CountCurve
