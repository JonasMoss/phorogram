module

public import TameRisk.Infinite.Patch

/-! # The lower bound at the points where the slope and f are bounded

`SquareRisk.Lower.Factor` has this bound inside the proof of `lower_factor`, after a step that needs an
integrable rate. Here it is stated by itself, for a density in L² with a derivative almost everywhere. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Infinite
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk
open SquareRisk.Lower hiding low_average

variable {f : ℝ → ℝ} {R K θ ε ς : ℝ} {T k : ℕ}

/-- **The average over the good blocks**, as `SquareRisk.Lower.low_average`. -/
theorem low_average (h : SDens f) (hs : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) (hT : 0 < T) (hk : 0 < k)
    (hθ : 0 < θ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => ∫ x, (low f (deriv f) R).indicator (fun x =>
      if NearSq f (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ R (R+R) θ then
        min (blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) K else 0) x ∂unitVol) atTop
      (𝓝 (∫ x, (low f (deriv f) R).indicator (fun x => min (riskAt f (deriv f) T k x) K) x ∂unitVol)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => if NearSq f (blocks T n) J R (R+R) θ then
      min (blockRisk f n (blocks T n) (T*k) J) K else 0) _).indicator
        (low_measurable h (measurable_deriv f) R)).aestronglyMeasurable
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    split_ifs
    · rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hK)]
      exact min_le_right _ _
    · simpa using hK
  · filter_upwards [ae_Ioo, hs] with x hx hd
    by_cases hxS : x ∈ low f (deriv f) R
    · simp only [indicator_of_mem hxS]
      refine ((block_limit h hT hk hx hd).min tendsto_const_nhds).congr' ?_
      filter_upwards [near_sq h hT hx.1.le (slopeAt_of_hasDerivAt hd.hasDerivAt) hθ hxS.1 hxS.2.1] with n hn
      rw [ite_eq_left hn]
    · simp only [indicator_of_notMem hxS]; exact tendsto_const_nhds

/-- **The lower bound from the points where the slope and f are at most R.** The proof is that of
`SquareRisk.Lower.lower_factor`. The rate need not be integrable. -/
theorem lower_low (h : SDens f) (hs : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) (hR0 : 0 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop,
      ∫ x, (low f (deriv f) R).indicator (fun x => sharpC * rateAt f (deriv f) x) x ∂unitVol - 13*ς ≤
      (1+8*ε) * ((n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) := by
  obtain ⟨W, hW, hg⟩ := Lower.sq_mean
  have hg := hg h
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := R+R+1) (M := W) (γ := 2*R^2) (δ := ς/(36*R^2+1)) (by positivity) hε hς
      (by positivity)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  let A := 5*(1+1/ε) + 4*(8*T/(ε*η^2)) + 16
  have hA : 0 < A := by positivity
  obtain ⟨θ, hθ, hθA⟩ : ∃ θ : ℝ, 0 < θ ∧ A*θ^2*(T:ℝ)^2 ≤ ς := by
    refine ⟨√(ς/(A*(T:ℝ)^2)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have hE : goodErr T R θ ε η * (T:ℝ)^2 ≤ 3*ς := by
    have h1 : goodErr T R θ ε η * (T:ℝ)^2 =
        2*η*(2*R^2)*T + 36*R^2*(3/T) + A*θ^2*(T:ℝ)^2 := by
      simp only [goodErr, A]; field_simp; ring
    have h2 : 36*R^2*(3/T) ≤ ς := by
      refine (mul_le_mul_of_nonneg_left hTδ (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let K := T*(R^2/12+R)
  have hK : 0 ≤ K := by positivity
  have hlim := ((blocks_ratio T).mul (low_average (R := R) h hs hT0 hk hθ hK)).sub
    (errors_tendsto hT0 (4*(8*T/(ε*η^2))) (√(W*T*k)) ((R+R+1)/k) (4*(16*√W)) (3*(R+R+1)*√T)
      (goodErr T R θ ε η))
  have hlt : ∫ x, (low f (deriv f) R).indicator (fun x => sharpC * rateAt f (deriv f) x) x ∂unitVol - 13*ς <
      1/T * (∫ x, (low f (deriv f) R).indicator (fun x => min (riskAt f (deriv f) T k x) K) x ∂unitVol) -
        (4*(8*T/(ε*η^2)) * (√(W*T*k) * ((R+R+1)/k)) / T + 4*(16*√W) * (3*(R+R+1)*√T) / T +
        goodErr T R θ ε η * (T:ℝ)^2) := by
    have h1 := low_ge h (measurable_deriv f) hT0 hk hR0
    have h2 : 4*(8*T/(ε*η^2)) * (√(W*T*k) * ((R+R+1)/k)) / T =
        4*(8/(ε*η^2) * (√(W*T*k) * ((R+R+1)/k))) := by field_simp
    have h3 : 4*(16*√W) * (3*(R+R+1)*√T) / T = 4*(16*√W * (3*(R+R+1)*√T) / T) := by ring
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt,
    hg T k R (R+R) θ ε η K hT hk (by positivity) hε hε1 hη hη1 hkη, eventually_gt_atTop 0]
    with n h1 h2 hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let F (J : ℕ) : ℝ := if NearSq f (blocks T n) J R (R+R) θ then
    min (blockRisk f n (blocks T n) (T*k) J) K else 0
  have hF (J : ℕ) : 0 ≤ F J := by
    simp only [F]; split_ifs
    exacts [le_min (blockRisk_nonneg _ _ _ _ _) hK, le_rfl]
  have h3 : ∫ x, (low f (deriv f) R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol ≤
      (∑ J ∈ Finset.range (blocks T n), F J)/blocks T n := by
    rw [← step_integral F hN]
    refine integral_mono ((step_integrable F _).indicator (low_measurable h (measurable_deriv f) R))
      (step_integrable F _) fun x => ?_
    exact indicator_le_self' (fun _ _ => hF _) x
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (blocks T n:ℝ)/(n:ℝ)^(1/3:ℝ))
  have h5 : (blocks T n:ℝ)/(n:ℝ)^(1/3:ℝ) * ((∑ J ∈ Finset.range (blocks T n), F J)/blocks T n) =
      (∑ J ∈ Finset.range (blocks T n), F J)/(n:ℝ)^(1/3:ℝ) := by field_simp
  rw [h5] at h4
  have h6 := div_le_div_of_nonneg_right h2 ht.le
  rw [add_div] at h6
  rw [scaled_eq hn, ← mul_div_assoc (1+8*ε)]
  change (∑ J ∈ Finset.range (blocks T n), F J)/(n:ℝ)^(1/3:ℝ) ≤ _ at h6
  change _ < _ * (∫ x, (low f (deriv f) R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol) - _ at h1
  linarith

end OracleCount.TameRisk.Infinite
