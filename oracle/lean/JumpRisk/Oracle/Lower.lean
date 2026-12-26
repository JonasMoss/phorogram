module

public import JumpRisk.Oracle.Good

/-! # The lower bound for bounded variation

Points with slope at most R lie in good blocks for large n, so the sum over the good blocks has a
limit that is at least the integral over these points. The parameters are chosen in the order R, T,
η, k, θ, where θ measures the distance to the tangents. The bound is proved on a set E, as only the
blocks in a window are compared for a density on the line. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M S ε ς : ℝ} {T k : ℕ} {E : Set ℝ} {Q : ℕ → ℕ → Prop}
  {μ : ∀ n : ℕ, Measure (Fin n → ℝ)} {g : ∀ n : ℕ, (Fin n → ℝ) → Fin n → ℝ}
  {o : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

/-- Points with slope at most R. -/
def flat (f : ℝ → ℝ) (R : ℝ) : Set ℝ := {x | |deriv f x| ≤ R}

theorem flat_measurable (f : ℝ → ℝ) (R : ℝ) : MeasurableSet (flat f R) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_deriv f)) measurable_const

namespace VDens
variable (h : VDens f M v)
include h

/-- The steep points have a small part in the constant. -/
theorem flat_large (hς : 0 < ς) (hE : MeasurableSet E) : ∃ R : ℝ,
    sharpC * (∫ x, E.indicator (rate f) x ∂unitVol) - ς ≤
      ∫ x, (flat f R ∩ E).indicator (fun x => sharpC * rate f x) x ∂unitVol := by
  have h0 (x : ℝ) : 0 ≤ sharpC * rate f x := mul_nonneg sharpC_nonneg (h.rate_nonneg x)
  have h1 : Tendsto (fun R : ℕ => ∫ x, (flat f R ∩ E).indicator (fun x => sharpC * rate f x) x
      ∂unitVol) atTop (𝓝 (∫ x, sharpC * E.indicator (rate f) x ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => sharpC * rate f x) (fun R => ?_)
      (h.rate_integrable.const_mul _) (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact ((h.rate_measurable.const_mul _).indicator
        ((flat_measurable f _).inter hE)).aestronglyMeasurable
    · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (h0 x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |deriv f x|]
        with R hR
      have hx : x ∈ flat f R := hR
      by_cases hxE : x ∈ E <;> simp [hx, hxE]
  rw [integral_const_mul] at h1
  obtain ⟨R, hR⟩ := (h1.eventually_const_lt (sub_lt_self _ hς)).exists
  exact ⟨R, hR.le⟩

/-- The model risk at flat points is not cut off and is at least the constant. -/
theorem flat_ge (hT : 0 < T) (hk : 0 < k) (R : ℝ)
    (hE : MeasurableSet E) :
    ∫ x, (flat f R ∩ E).indicator (fun x => sharpC * rate f x) x ∂unitVol ≤
      1/T * ∫ x, (flat f R ∩ E).indicator
        (fun x => min (pointRisk f T k x) (T*(R^2/12+M))) x ∂unitVol := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hK : 0 ≤ T*(R^2/12+M) := by have := h.M_nonneg; positivity
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (Integrable.const_mul ?_ _)
    (ae_of_all _ fun x => ?_)
  · exact indicator_nonneg (fun x _ => mul_nonneg sharpC_nonneg (h.rate_nonneg x)) x
  · refine Integrable.indicator (Integrable.of_bound ((h.pointRisk_measurable T k).min
      measurable_const).aestronglyMeasurable (T*(R^2/12+M)) (ae_of_all _ fun x => ?_))
      ((flat_measurable f R).inter hE)
    rw [Real.norm_of_nonneg (le_min (h.pointRisk_nonneg T k x) hK)]
    exact min_le_right _ _
  · by_cases hx : x ∈ flat f R ∩ E
    · simp only [indicator_of_mem hx]
      have h1 : pointRisk f T k x ≤ T*(R^2/12+M) := by
        refine (modelRisk_le (h.nonneg x) hT hk).trans ?_
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (show |deriv f x| ≤ R from hx.1) 2
        have h3 := h.le x
        gcongr
      rw [min_eq_left h1]
      have h3 := modelRisk_ge (abs_nonneg (deriv f x)) (h.nonneg x) (one_div_pos.mpr hk')
        (Nat.mul_pos hT hk)
      rw [one_div_mul_eq_div, le_div_iff₀ hT']
      refine le_of_eq_of_le ?_ h3
      rw [mul_comm |deriv f x|, rate]; push_cast; field_simp
    · simp only [indicator_of_notMem hx, mul_zero, le_refl]

/-- The lower bound with a factor close to one. -/
theorem lower_factor (hc : Compared f Q μ g o S) (hE : MeasurableSet E)
    (hQ : ∀ T, 0 < T → ∀ᵐ x ∂unitVol, x ∈ E →
      ∀ᶠ n in atTop, Q (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, E.indicator (rate f) x ∂unitVol) - 13*ς ≤
      (1+8*ε) * ((n:ℝ)^(2/3:ℝ) * ∫ X, o n X ∂μ n) := by
  obtain ⟨W, hW, hg⟩ := good_mean
  have hg := hg h.toBDens hc
  obtain ⟨R, hΛ⟩ := h.flat_large hς hE
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := M) (M := W) (γ := 2*R^2) (δ := ς/(36*R^2+1)) (by positivity) hε hς (by positivity)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  let D := 5*(1+1/ε) + 4*(8*T/(ε*η^2)) + 16
  have hD : 0 < D := by positivity
  obtain ⟨θ, hθ, hθD⟩ : ∃ θ : ℝ, 0 < θ ∧ D*θ^2*(T:ℝ)^2 ≤ ς := by
    refine ⟨√(ς/(D*(T:ℝ)^2)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have hB : goodErr T R θ ε η * (T:ℝ)^2 ≤ 3*ς := by
    have h1 : goodErr T R θ ε η * (T:ℝ)^2 =
        2*η*(2*R^2)*T + 36*R^2*(3/T) + D*θ^2*(T:ℝ)^2 := by
      simp only [goodErr, D]; field_simp; ring
    have h2 : 36*R^2*(3/T) ≤ ς := by
      refine (mul_le_mul_of_nonneg_left hTδ (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let K := T*(R^2/12+M)
  have hK : 0 ≤ K := by have := h.M_nonneg; positivity
  let P (n J : ℕ) : Prop := GoodBlock f Q R θ (blocks T n) J
  have hP : ∀ᵐ x ∂unitVol, x ∈ flat f R ∩ E →
      ∀ᶠ n in atTop, P n ⌊(blocks T n:ℝ)*x⌋₊ := by
    filter_upwards [h.diff, ae_restrict_mem measurableSet_Ioc, hQ T hT0]
      with x hd hx hb hxR
    exact (hb hxR.2).and (near_line hT0 hx.1.le hd hθ hxR.1)
  have hSm := (flat_measurable f R).inter hE
  have hlim := ((blocks_ratio T).mul (h.average hT0 hk hSm hP hK)).sub
    (errors_tendsto hT0 (4*(8*T/(ε*η^2))) (√(W*T*k)) (M/k) (4*(16*√W)) (3*M*√T)
      (goodErr T R θ ε η))
  have hlt : sharpC * (∫ x, E.indicator (rate f) x ∂unitVol) - 13*ς <
      1/T * (∫ x, (flat f R ∩ E).indicator
        (fun x => min (pointRisk f T k x) K) x ∂unitVol) -
        (4*(8*T/(ε*η^2)) * (√(W*T*k) * (M/k)) / T + 4*(16*√W) * (3*M*√T) / T +
        goodErr T R θ ε η * (T:ℝ)^2) := by
    have h1 := h.flat_ge hT0 hk R hE
    have h2 : 4*(8*T/(ε*η^2)) * (√(W*T*k) * (M/k)) / T =
        4*(8/(ε*η^2) * (√(W*T*k) * (M/k))) := by field_simp
    have h3 : 4*(16*√W) * (3*M*√T) / T = 4*(16*√W * (3*M*√T) / T) := by ring
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt,
    hg T k R θ ε η K hT hk hθ.le hε hε1 hη hη1 hkη, eventually_gt_atTop 0] with n h1 h2 hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let F (J : ℕ) : ℝ := if P n J then min (blockRisk f n (blocks T n) (T*k) J) K else 0
  have hF (J : ℕ) : 0 ≤ F J := by
    simp only [F]; split_ifs
    exacts [le_min (blockRisk_nonneg _ _ _ _ _) hK, le_rfl]
  have h3 : ∫ x, (flat f R ∩ E).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol ≤
      (∑ J ∈ Finset.range (blocks T n), F J)/blocks T n := by
    rw [← step_integral F hN]
    refine integral_mono ((step_integrable F _).indicator hSm)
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
  change _ < _ * (∫ x, (flat f R ∩ E).indicator
    (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol) - _ at h1
  linarith

/-- **The lower bound.** -/
theorem lower_on (hc : Compared f Q μ g o S) (hE : MeasurableSet E)
    (hQ : ∀ T, 0 < T → ∀ᵐ x ∂unitVol, x ∈ E →
      ∀ᶠ n in atTop, Q (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, E.indicator (rate f) x ∂unitVol) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, o n X ∂μ n := by
  set Λ := sharpC * (∫ x, E.indicator (rate f) x ∂unitVol)
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (integral_nonneg (indicator_nonneg fun x _ => h.rate_nonneg x))
  let e := min (1/3) (ε/(16*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 16*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(16*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [h.lower_factor hc hE hQ he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 39))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

/-- The lower bound on [0,1]. -/
theorem lower (hi : ∀ n : ℕ, 1 ≤ n → Integrable (oracleLoss f) (iidLaw (densLaw f) n))
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, rate f x ∂unitVol) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n := by
  simpa only [indicator_univ] using h.lower_on (h.compared hi) MeasurableSet.univ
    (fun _ _ => ae_of_all _ fun _ _ => Eventually.of_forall fun _ => trivial) hε

end VDens
end OracleCount.JumpRisk
