module

public import JumpRisk.Line.Lower

/-! # The limit of the lower bound

The parameters are chosen as for [0,1], for one window. Then the window grows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open LineRisk SharpRisk

variable {f v : ℝ → ℝ} {M V W α β ε ς : ℝ} {n T k : ℕ} {S : Set ℝ}

/-- The steep points have a small part in the constant, also inside S. -/
theorem flat_large_on (h : VDens f M v) (hς : 0 < ς) (hS : MeasurableSet S) : ∃ R : ℝ,
    sharpC * (∫ x, S.indicator (rate f) x ∂unitVol) - ς ≤
      ∫ x, (flat f R ∩ S).indicator (fun x => sharpC * rate f x) x ∂unitVol := by
  obtain ⟨R, hR⟩ := h.flat_large hς
  refine ⟨R, ?_⟩
  have hi := h.rate_integrable.const_mul sharpC
  have hF := flat_measurable f R
  have h1 := integral_mono (μ := unitVol) ((h.rate_integrable.indicator hS).const_mul sharpC)
    ((hi.indicator (hF.inter hS)).add (hi.sub (hi.indicator hF))) fun x => by
      have h0 := mul_nonneg sharpC_nonneg (h.rate_nonneg x)
      by_cases a : x ∈ S <;> by_cases b : x ∈ flat f R <;>
        simp [a, b, h0]
  rw [integral_const_mul, integral_add' (hi.indicator (hF.inter hS)) (hi.sub (hi.indicator hF)),
    integral_sub' hi (hi.indicator hF), integral_const_mul] at h1
  linarith

/-- The model risk at flat points is not cut off and is at least the constant. -/
theorem flat_ge_on (h : VDens f M v) (hT : 0 < T) (hk : 0 < k) (R : ℝ) (hS : MeasurableSet S) :
    ∫ x, (flat f R ∩ S).indicator (fun x => sharpC * rate f x) x ∂unitVol ≤
      1/T * ∫ x, (flat f R ∩ S).indicator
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
      ((flat_measurable f R).inter hS)
    rw [Real.norm_of_nonneg (le_min (h.pointRisk_nonneg T k x) hK)]
    exact min_le_right _ _
  · by_cases hx : x ∈ flat f R ∩ S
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

/-- The lower bound for one window, with a factor close to one. -/
theorem lower_factor (h : LineV f M v V) (w : Win f (-(W/2)) W α β)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f)))
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) : ∀ᶠ n : ℕ in atTop,
      sharpC * (∫ x, (Icc α β).indicator (rate (emb f (-(W/2)) W α β)) x ∂unitVol) - 13*ς ≤
        (1+8*ε) * ((n:ℝ)^(2/3:ℝ) * (W * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f))) := by
  obtain ⟨Ω, hΩ, hg⟩ := good_mean
  have hφ := w.emb_vdens h
  have hg := hg h w hi
  have hS : MeasurableSet (Icc α β) := measurableSet_Icc
  set φ := emb f (-(W/2)) W α β
  set M' := embBound f M (-(W/2)) W α β
  obtain ⟨R, hΛ⟩ := flat_large_on hφ hς hS
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := M') (M := Ω) (γ := 2*R^2) (δ := ς/(36*R^2+1)) (by positivity) hε hς (by positivity)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  let D := 5*(1+1/ε) + 4*(8*T/(ε*η^2)) + 16
  have hD : 0 < D := by positivity
  obtain ⟨θ, hθ, hθD⟩ : ∃ θ : ℝ, 0 < θ ∧ D*θ^2*(T:ℝ)^2 ≤ ς := by
    refine ⟨√(ς/(D*(T:ℝ)^2)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have hE : goodErr T R θ ε η * (T:ℝ)^2 ≤ 3*ς := by
    have h1 : goodErr T R θ ε η * (T:ℝ)^2 =
        2*η*(2*R^2)*T + 36*R^2*(3/T) + D*θ^2*(T:ℝ)^2 := by
      simp only [goodErr, D]; field_simp; ring
    have h2 : 36*R^2*(3/T) ≤ ς := by
      refine (mul_le_mul_of_nonneg_left hTδ (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let K := T*(R^2/12+M')
  have hK : 0 ≤ K := by have := hφ.M_nonneg; positivity
  let P (n J : ℕ) : Prop := Good f W α β R θ (blocks T n) J
  have hP : ∀ᵐ x ∂unitVol, x ∈ flat φ R ∩ Icc α β →
      ∀ᶠ n in atTop, P n ⌊(blocks T n:ℝ)*x⌋₊ := by
    filter_upwards [hφ.diff, ae_restrict_mem measurableSet_Ioc, ae_inner hT0 α β]
      with x hd hx hb hxR
    exact (hb hxR.2).and (near_line hT0 hx.1.le hd hθ hxR.1)
  have hSm := (flat_measurable φ R).inter hS
  have hlim := ((blocks_ratio T).mul (hφ.average hT0 hk hSm hP hK)).sub
    (errors_tendsto hT0 (4*(8*T/(ε*η^2))) (√(Ω*T*k)) (M'/k) (4*(16*√Ω)) (3*M'*√T)
      (goodErr T R θ ε η))
  have hlt : sharpC * (∫ x, (Icc α β).indicator (rate φ) x ∂unitVol) - 13*ς <
      1/T * (∫ x, (flat φ R ∩ Icc α β).indicator
        (fun x => min (pointRisk φ T k x) K) x ∂unitVol) -
        (4*(8*T/(ε*η^2)) * (√(Ω*T*k) * (M'/k)) / T + 4*(16*√Ω) * (3*M'*√T) / T +
        goodErr T R θ ε η * (T:ℝ)^2) := by
    have h1 := flat_ge_on hφ hT0 hk R hS
    have h2 : 4*(8*T/(ε*η^2)) * (√(Ω*T*k) * (M'/k)) / T =
        4*(8/(ε*η^2) * (√(Ω*T*k) * (M'/k))) := by field_simp
    have h3 : 4*(16*√Ω) * (3*M'*√T) / T = 4*(16*√Ω * (3*M'*√T) / T) := by ring
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt,
    hg T k R θ ε η K hT hk hθ.le hε hε1 hη hη1 hkη, eventually_gt_atTop 0] with n h1 h2 hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let F (J : ℕ) : ℝ := if P n J then min (blockRisk φ n (blocks T n) (T*k) J) K else 0
  have hF (J : ℕ) : 0 ≤ F J := by
    simp only [F]; split_ifs
    exacts [le_min (blockRisk_nonneg _ _ _ _ _) hK, le_rfl]
  have h3 : ∫ x, (flat φ R ∩ Icc α β).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol ≤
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
  change _ < _ * (∫ x, (flat φ R ∩ Icc α β).indicator
    (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol) - _ at h1
  linarith

/-- **The lower bound on the line.** -/
theorem line_lower (h : LineV f M v V)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f)))
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, rate f x) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) := by
  have ht : Tendsto (fun W : ℝ => 3/8*W) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h1 := (intervalIntegral_tendsto_integral h.rate_int
    (tendsto_neg_atTop_atBot.comp ht) ht).const_mul sharpC
  obtain ⟨W, h2, hW⟩ := ((h1.eventually_const_lt (sub_lt_self _ (half_pos hε))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp] at h2
  have w : Win f (-(W/2)) W (1/8) (7/8) :=
    ⟨hW, by norm_num, by norm_num, by norm_num, fun h0 => by norm_num at h0⟩
  set Λ := sharpC * ∫ x in -(3/8*W)..3/8*W, rate f x
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by linarith) h.rate_nn)
  have h3 : sharpC * (∫ x, (Icc (1/8:ℝ) (7/8)).indicator
      (rate (emb f (-(W/2)) W (1/8) (7/8))) x ∂unitVol) = W*Λ := by
    rw [integral_part (by norm_num) (by norm_num) (by norm_num),
      rate_emb h hW le_rfl (by norm_num) le_rfl, show -(W/2)+W*(1/8) = -(3/8*W) by ring,
      show -(W/2)+W*(7/8) = 3/8*W by ring]
    ring
  let e := min (1/3) (ε/(32*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 32*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(32*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [lower_factor h w hi he (min_le_left _ _) (div_pos (mul_pos hW hε)
    (by norm_num : (0:ℝ) < 52))] with n h4
  rw [h3] at h4
  set y := (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)
  have h5 : Λ - ε/4 ≤ (1+8*e)*y := by
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (h4.trans_eq ?_)) hW
    · ring
    · simp only [y]; ring
  by_contra! h6
  have h7 := mul_le_mul_of_nonneg_left (h6.le.trans (by linarith : _ ≤ Λ)) he.le
  linarith

end OracleCount.JumpRisk.OnLine
