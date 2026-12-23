module

public import LineRisk.Lower

/-! # The lower bound with the limit of the errors

For every K the scaled oracle risk on the line is at least the constant times the integral over
[-K,K], up to a small error. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ}

/-- The lower bound with a factor close to one. -/
theorem mid_lower_factor (h : LineH1 f) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y))
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y)) {ε ς : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) - 22*ς ≤
      (1+3*ε) * ((n:ℝ)^(2/3:ℝ) * (W * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f))) := by
  obtain ⟨M, hM, hcm⟩ := mid_compare_mean
  obtain ⟨δ, hδ, hcm⟩ := hcm h hD hW hφ hγ hς
  have hγ0 : 0 ≤ ∫ x in (0:ℝ)..1, γ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, γ x ^ 2) (M := M) hγ0 hε hς hδ
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hlim := (midSum_tendsto hD hT0 hk).sub (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) - 22*ς <
      (∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k)) / T -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mid_mesh_ge hD hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, hcm T k ε η hT hTδ hk hε hε1 hη hη1 hkη,
    eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine h1.le.trans ?_
  rw [scaled_eq hn, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  linarith

/-- **Lower bound on the line.** The loss outside [-K,K] is dropped. -/
theorem line_lower (h : LineH1 f) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x in -K..K, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) := by
  have hW : 0 < 4*K := by positivity
  obtain ⟨φ, γ, hD, hφ, hγ⟩ := exists_embed h (-(2*K)) hW
  have hc := mid_const h hW hφ hγ
  rw [show -(2*K)+4*K*(1/4) = -K by ring, show -(2*K)+4*K*(3/4) = K by ring] at hc
  set Λ := sharpC * (∫ x in -K..K, (f x * |deriv f x|)^(2/3:ℝ)) with hΛe
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun x =>
      Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _)
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [mid_lower_factor h hD hW hφ hγ he (min_le_left _ _)
    (show 0 < 4*K*(ε/44) by positivity)] with n h1
  rw [hc] at h1
  have h1' : 4*K*(Λ - ε/2) ≤ 4*K*((1+3*e) *
      ((n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f))) := by
    rw [hΛe]; linarith
  have h1 := le_of_mul_le_mul_left h1' hW
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.LineRisk
