module

public import RoughRisk.Lower.Sum
public import JumpRisk.Oracle.Lower

/-! # The lower bound for the best bins

`roughLower_of`: the lower bound follows from the limit of one block. Points with a mean square
slope of size at most R lie in good blocks for large n. So the sum over the good blocks has a limit
that is at least the integral over these points. As in `JumpRisk.Oracle.Lower`, the parameters are
chosen in the order R, T, η, k, θ. Here D is a measurable version of the slope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk

variable {f D : ℝ → ℝ} {M R K θ ε ς : ℝ} {T k : ℕ}

/-- The integrand of the limit for a slope D. -/
def rateAt (f D : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |D x|) ^ (2/3:ℝ)

/-- The scaled risk of the model at x for a slope D. -/
def riskAt (f D : ℝ → ℝ) (T k : ℕ) (x : ℝ) : ℝ := modelRisk |D x| (f x) (1/k) (T*k)

/-- Points with slope at most R. -/
def low (D : ℝ → ℝ) (R : ℝ) : Set ℝ := {x | |D x| ≤ R}

theorem low_measurable (hD : Measurable D) (R : ℝ) : MeasurableSet (low D R) :=
  measurableSet_le (continuous_abs.measurable.comp hD) measurable_const

theorem rateAt_nonneg (h : BDens f M) (D : ℝ → ℝ) (x : ℝ) : 0 ≤ rateAt f D x :=
  Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _

theorem riskAt_nonneg (h : BDens f M) (D : ℝ → ℝ) (T k : ℕ) (x : ℝ) : 0 ≤ riskAt f D T k x :=
  modelRisk_nonneg _ (h.nonneg x) (by positivity) _

theorem riskAt_measurable (h : BDens f M) (hD : Measurable D) (T k : ℕ) :
    Measurable (riskAt f D T k) :=
  (modelRisk_continuous (1/k) (T*k)).measurable.comp
    ((continuous_abs.measurable.comp hD).prodMk h.meas)

/-- The points with a large slope have a small part in the constant. -/
theorem low_large (h : BDens f M) (hD : Measurable D) (hi : Integrable (rateAt f D) unitVol)
    (hς : 0 < ς) : ∃ R : ℝ, 0 ≤ R ∧ sharpC * (∫ x, rateAt f D x ∂unitVol) - ς ≤
      ∫ x, (low D R).indicator (fun x => sharpC * rateAt f D x) x ∂unitVol := by
  have h0 (x : ℝ) : 0 ≤ sharpC * rateAt f D x := mul_nonneg sharpC_nonneg (rateAt_nonneg h D x)
  have h1 : Tendsto (fun R : ℕ => ∫ x, (low D R).indicator (fun x => sharpC * rateAt f D x) x
      ∂unitVol) atTop (𝓝 (∫ x, sharpC * rateAt f D x ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => sharpC * rateAt f D x) (fun R => ?_)
      (hi.const_mul _) (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (hi.const_mul _).aestronglyMeasurable.indicator (low_measurable hD _)
    · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (h0 x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |D x|] with R hR
      rw [indicator_of_mem (show x ∈ low D R from hR)]
  rw [integral_const_mul] at h1
  obtain ⟨R, hR⟩ := (h1.eventually_const_lt (sub_lt_self _ hς)).exists
  exact ⟨R, R.cast_nonneg, hR.le⟩

/-- The model risk at these points is not cut off and is at least the constant. -/
theorem low_ge (h : BDens f M) (hD : Measurable D) (hT : 0 < T) (hk : 0 < k) (R : ℝ) :
    ∫ x, (low D R).indicator (fun x => sharpC * rateAt f D x) x ∂unitVol ≤
      1/T * ∫ x, (low D R).indicator
        (fun x => min (riskAt f D T k x) (T*(R^2/12+M))) x ∂unitVol := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hK : 0 ≤ T*(R^2/12+M) := by have := h.M_nonneg; positivity
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (Integrable.const_mul ?_ _)
    (ae_of_all _ fun x => ?_)
  · exact indicator_nonneg (fun x _ => mul_nonneg sharpC_nonneg (rateAt_nonneg h D x)) x
  · refine Integrable.indicator (Integrable.of_bound ((riskAt_measurable h hD T k).min
      measurable_const).aestronglyMeasurable (T*(R^2/12+M)) (ae_of_all _ fun x => ?_))
      (low_measurable hD R)
    rw [Real.norm_of_nonneg (le_min (riskAt_nonneg h D T k x) hK)]
    exact min_le_right _ _
  · by_cases hx : x ∈ low D R
    · simp only [indicator_of_mem hx]
      have h1 : riskAt f D T k x ≤ T*(R^2/12+M) := by
        refine (modelRisk_le (h.nonneg x) hT hk).trans ?_
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (show |D x| ≤ R from hx) 2
        have h3 := h.le x
        gcongr
      rw [min_eq_left h1]
      have h3 := modelRisk_ge (abs_nonneg (D x)) (h.nonneg x) (one_div_pos.mpr hk')
        (Nat.mul_pos hT hk)
      rw [one_div_mul_eq_div, le_div_iff₀ hT']
      refine le_of_eq_of_le ?_ h3
      rw [mul_comm |D x|, rateAt]; push_cast; field_simp
    · simp only [indicator_of_notMem hx, mul_zero, le_refl]

/-- **The average over the good blocks.** -/
theorem low_average (hB : BlockLimit) (h : BDens f M) (hD : Measurable D)
    (hs : ∀ᵐ x ∂unitVol, SlopeAt f x (D x)) (hT : 0 < T) (hk : 0 < k) (hθ : 0 < θ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => ∫ x, (low D R).indicator (fun x =>
      if NearSq f (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ R (M+R) θ then
        min (blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) K else 0) x ∂unitVol) atTop
      (𝓝 (∫ x, (low D R).indicator (fun x => min (riskAt f D T k x) K) x ∂unitVol)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => if NearSq f (blocks T n) J R (M+R) θ then
      min (blockRisk f n (blocks T n) (T*k) J) K else 0) _).indicator
        (low_measurable hD R)).aestronglyMeasurable
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    split_ifs
    · rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hK)]
      exact min_le_right _ _
    · simpa using hK
  · filter_upwards [ae_Ioo, hs] with x hx hd
    by_cases hxS : x ∈ low D R
    · simp only [indicator_of_mem hxS]
      refine ((hB f M h T k hT hk x ⟨hx.1.le, hx.2⟩ (D x) hd).min tendsto_const_nhds).congr' ?_
      filter_upwards [near_sq h hT hx.1.le hd hθ hxS] with n hn
      rw [ite_eq_left hn]; rfl
    · simp only [indicator_of_notMem hxS]; exact tendsto_const_nhds

/-- The lower bound with a factor close to one. -/
theorem lower_factor (hB : BlockLimit) (h : BDens f M) (hD : Measurable D)
    (hs : ∀ᵐ x ∂unitVol, SlopeAt f x (D x)) (hi : Integrable (rateAt f D) unitVol)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, rateAt f D x ∂unitVol) - 13*ς ≤
      (1+8*ε) * ((n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) := by
  obtain ⟨W, hW, hg⟩ := sq_mean
  have hg := hg h
  have hM := h.M_nonneg
  obtain ⟨R, hR0, hΛ⟩ := low_large h hD hi hς
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := M) (M := W) (γ := 2*R^2) (δ := ς/(36*R^2+1)) (by positivity) hε hς (by positivity)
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
  let K := T*(R^2/12+M)
  have hK : 0 ≤ K := by positivity
  have hlim := ((blocks_ratio T).mul (low_average (R := R) hB h hD hs hT0 hk hθ hK)).sub
    (errors_tendsto hT0 (4*(8*T/(ε*η^2))) (√(W*T*k)) (M/k) (4*(16*√W)) (3*M*√T)
      (goodErr T R θ ε η))
  have hlt : sharpC * (∫ x, rateAt f D x ∂unitVol) - 13*ς <
      1/T * (∫ x, (low D R).indicator (fun x => min (riskAt f D T k x) K) x ∂unitVol) -
        (4*(8*T/(ε*η^2)) * (√(W*T*k) * (M/k)) / T + 4*(16*√W) * (3*M*√T) / T +
        goodErr T R θ ε η * (T:ℝ)^2) := by
    have h1 := low_ge h hD hT0 hk R
    have h2 : 4*(8*T/(ε*η^2)) * (√(W*T*k) * (M/k)) / T =
        4*(8/(ε*η^2) * (√(W*T*k) * (M/k))) := by field_simp
    have h3 : 4*(16*√W) * (3*M*√T) / T = 4*(16*√W * (3*M*√T) / T) := by ring
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt,
    hg T k R (M+R) θ ε η K hT hk (by positivity) hε hε1 hη hη1 hkη, eventually_gt_atTop 0]
    with n h1 h2 hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let F (J : ℕ) : ℝ := if NearSq f (blocks T n) J R (M+R) θ then
    min (blockRisk f n (blocks T n) (T*k) J) K else 0
  have hF (J : ℕ) : 0 ≤ F J := by
    simp only [F]; split_ifs
    exacts [le_min (blockRisk_nonneg _ _ _ _ _) hK, le_rfl]
  have h3 : ∫ x, (low D R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol ≤
      (∑ J ∈ Finset.range (blocks T n), F J)/blocks T n := by
    rw [← step_integral F hN]
    refine integral_mono ((step_integrable F _).indicator (low_measurable hD R))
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
  change _ < _ * (∫ x, (low D R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol) - _ at h1
  linarith

/-- **The lower bound for the best bins**, from the limit of one block. -/
theorem roughLower_of (hB : BlockLimit) : RoughLower := by
  intro f M h hs hm hi ε hε
  let D := hm.mk (slope f)
  have hDe : slope f =ᵐ[unitVol] D := hm.ae_eq_mk
  have hr : roughRate f =ᵐ[unitVol] rateAt f D := by
    filter_upwards [hDe] with x hx
    rw [roughRate, rateAt, hx]
  have hL : roughLimit f = sharpC * ∫ x, rateAt f D x ∂unitVol := by
    rw [roughLimit, intervalIntegral.integral_of_le zero_le_one, ← integral_congr_ae hr]; rfl
  have hsD : ∀ᵐ x ∂unitVol, SlopeAt f x (D x) := by
    filter_upwards [hs, hDe] with x h1 h2
    rwa [← h2]
  rw [hL]
  set Λ := sharpC * ∫ x, rateAt f D x ∂unitVol
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg (integral_nonneg (rateAt_nonneg h D))
  let e := min (1/3) (ε/(16*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 16*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(16*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [lower_factor hB h hm.stronglyMeasurable_mk.measurable hsD (hi.congr hr) he
    (min_le_left _ _) (div_pos hε (by norm_num : (0:ℝ) < 39))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.RoughRisk
