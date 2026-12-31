import PilotJump.Cases

/-! # From closeness to the kernel estimate to the loss

If the fit is closer to the kernel estimate than f is, it cannot be too close to f (`loss_low`).
`Nice.order` puts the two partitions together. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {n : ℕ} {b M θ u v τ : ℝ} {f ψ : ℝ → ℝ} {Θ : Finset ℝ}

/-- The Hilbert space step, for numbers. -/
theorem loss_low {R U E γ : ℝ} (hU : 0 ≤ U) (hγ : 0 < γ) (h1 : U ≤ R - γ)
    (h2 : ∀ l : ℝ, 0 < l → R ≤ (1+l)*U + (1+1/l)*E) : γ^2/(6*R) ≤ E := by
  have hR : 0 < R := by linarith
  set l := γ/(2*R) with hl
  have l0 : 0 < l := by positivity
  have l1 : l ≤ 1/2 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  have e : l*R = γ/2 := by rw [hl]; field_simp
  have h3 := h2 l l0
  have h4 : (1+l)*U ≤ (1+l)*(R-γ) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : γ/2 ≤ (1+1/l)*E := by nlinarith [mul_pos l0 hγ]
  have h6 : (1+1/l)*l = l + 1 := by field_simp
  have h7 : γ/2*l ≤ (l+1)*E := by
    have := mul_le_mul_of_nonneg_right h5 l0.le
    calc γ/2*l ≤ (1+1/l)*E*l := this
      _ = ((1+1/l)*l)*E := by ring
      _ = _ := by rw [h6]
  have hE : 0 ≤ E := by
    by_contra hE
    have : (l+1)*E < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 hE)
    have : 0 < γ/2*l := by positivity
    linarith
  have e2 : γ^2/(6*R) = γ/2*l*(2/3) := by rw [hl]; field_simp; ring
  rw [e2]; nlinarith

theorem hist_meas (X : Fin n → ℝ) (B : Bins) : Measurable (histogram X B) := by
  rw [show histogram X B = fun x => (∑ i, barK B x (X i))/n from funext fun x => histogram_barK B X x]
  exact (Finset.measurable_fun_sum _ fun i _ => (barK_meas B).comp (measurable_id.prodMk measurable_const)).div_const _

theorem avg_bd {w : ℝ → ℝ → ℝ} {C : ℝ} (hC : ∀ x t, |w x t| ≤ C) (X : Fin n → ℝ) (x : ℝ) :
    |(∑ i, w x (X i))/n| ≤ C := by
  have c0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using c0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC _ _).trans ?_)
  simp [mul_comm]

/-- Two triangle inequalities for squared distances. -/
theorem Nice.triangle (h : Nice f ψ Θ M) (hb : 0 < b) (X : Fin n → ℝ) (B : Bins) :
    (∀ l : ℝ, 0 < l → sqDist (kernelPilot b X) f ≤ (1+l)*histLoss (kernelPilot b X) X B + (1+1/l)*histLoss f X B) ∧
    histLoss f X B ≤ 2*histLoss (kernelPilot b X) X B + 2*sqDist (kernelPilot b X) f := by
  obtain ⟨C₁, hC₁⟩ := barK_bd B
  obtain ⟨C₂, hC₂⟩ := ref_bd hb
  have mk : Measurable (kernelPilot b X) := (Finset.measurable_fun_sum _ fun i _ =>
    (PilotCv.refKernel_cont hb).measurable.comp (measurable_id.prodMk measurable_const)).div_const _
  have bH (x : ℝ) : |histogram X B x| ≤ C₁ := by rw [histogram_barK]; exact avg_bd hC₁ X x
  have bk (x : ℝ) : |kernelPilot b X x| ≤ C₂ := avg_bd hC₂ X x
  have sq {p q : ℝ → ℝ} {P Q : ℝ} (hp : Measurable p) (hq : Measurable q) (hP : ∀ x, |p x| ≤ P) (hQ : ∀ x, |q x| ≤ Q) :
      Integrable (fun x => (p x - q x)^2) unitVol :=
    unit_bd_int (C := (P+Q)^2) ((hp.sub hq).pow_const 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hP x) (hQ x))) 2
  have i1 := sq mk h.meas bk h.abs_bd
  have i2 := sq (hist_meas X B) mk bH bk
  have i3 := sq (hist_meas X B) h.meas bH h.abs_bd
  simp only [sqDist, histLoss, unit_int]
  constructor
  · intro l hl
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _)]
    refine integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) fun x => ?_
    set p := histogram X B x - kernelPilot b X x with hp
    set q := histogram X B x - f x with hq
    have e : kernelPilot b X x - f x = q - p := by rw [hp, hq]; ring
    have e2 : (1+l)*p^2 + (1+1/l)*q^2 - (q-p)^2 = (l*p+q)^2/l := by field_simp; ring
    have : 0 ≤ (l*p+q)^2/l := by positivity
    simp only [e]; linarith
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i1.const_mul _)]
    refine integral_mono i3 ((i2.const_mul _).add (i1.const_mul _)) fun x => ?_
    simp only
    nlinarith [sq_nonneg ((histogram X B x - kernelPilot b X x) - (kernelPilot b X x - f x))]

/-- The risk of the kernel estimate. -/
theorem Nice.risk_le (h : Nice f ψ Θ M) (hn : 0 < n) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∫ X : Fin n → ℝ, sqDist (kernelPilot b X) f ∂GeneralPilot.sampleLaw f n ≤ (M*h.cS + 4)*(1/(n*b) + b) := by
  have := unitVol_isProb
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hM := h.M_nonneg
  obtain ⟨C, hC⟩ := ref_bd hb
  have mk : Measurable (Function.uncurry (refKernel b)) := (PilotCv.refKernel_cont hb).measurable
  have l2 (X : Fin n → ℝ) : sqDist (kernelPilot b X) f = ∫ x, ((∑ i, refKernel b x (X i))/n - f x)^2 ∂unitVol := by
    rw [sqDist, unit_int]; rfl
  simp only [l2]
  rw [(lin_risk hn mk hC h.meas h.abs_bd).2]
  simp only [h.mean_ref hb]
  have hs := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b
  have hi : Integrable (Function.uncurry fun x t => refKernel b x t ^ 2) (unitVol.prod (densLaw f)) :=
    Integrable.of_bound (mk.pow_const 2).aestronglyMeasurable (C^2) (ae_of_all _ fun p => by
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2)
  have ds : Integrable (fun x => |sm b f x - f x|) unitVol := by
    refine (Integrable.sub (unit_bd_int (C := M) (sm_meas h.meas b) fun x => ?_) h.f_int).abs
    rw [abs_of_nonneg (hs x).1]; exact (hs x).2
  have q1 : Integrable (fun x => (∫ t, refKernel b x t ^ 2 ∂densLaw f)/n) unitVol := hi.integral_prod_left.div_const _
  have q2 : Integrable (fun x => M*|sm b f x - f x|) unitVol := ds.const_mul _
  have ptw (x : ℝ) : (sm b f x - f x)^2 + ((∫ t, refKernel b x t ^ 2 ∂densLaw f) - sm b f x ^ 2)/n ≤
      M*|sm b f x - f x| + (∫ t, refKernel b x t ^ 2 ∂densLaw f)/n := by
    have a1 : |sm b f x - f x| ≤ M := abs_sub_le_of_nonneg_of_le (hs x).1 (hs x).2 (h.nonneg _) (h.le _)
    have a2 : (sm b f x - f x)^2 ≤ M*|sm b f x - f x| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
    exact add_le_add a2 (div_le_div_of_nonneg_right (by linarith [sq_nonneg (sm b f x)]) hn'.le)
  have step := integral_mono_of_nonneg (μ := unitVol) (ae_of_all _ fun x => ?_) (q2.add q1) (ae_of_all _ ptw)
  · refine step.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add q2 q1, integral_const_mul, integral_div, integral_integral_swap hi]
    have a3 : ∫ t, ∫ x, refKernel b x t ^ 2 ∂unitVol ∂densLaw f ≤ 4/b := by
      have := integral_mono (μ := densLaw f) hi.integral_prod_right (integrable_const (4/b)) fun t => by
        rw [← unit_int]; exact PilotCv.col_sq_le hb hb1 t
      simpa using this
    have a4 := div_le_div_of_nonneg_right a3 hn'.le
    have a5 : 4/b/n = 4*(1/(n*b)) := by field_simp
    have a6 := mul_le_mul_of_nonneg_left (h.sm_error hb) hM
    have a7 : 0 ≤ M*h.cS := mul_nonneg hM h.cS_nonneg
    have a8 : 0 ≤ M*h.cS*(1/(n*b)) := mul_nonneg a7 (by positivity)
    rw [a5] at a4
    linarith
  · have k1 : MemLp (refKernel b x) 2 (densLaw f) :=
      MemLp.of_bound (mk.comp measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ (hC x))
    have k2 := ProbabilityTheory.variance_nonneg (refKernel b x) (densLaw f)
    rw [ProbabilityTheory.variance_eq_sub k1, h.mean_ref hb] at k2
    exact add_nonneg (sq_nonneg _) (div_nonneg k2 hn'.le)

/-- **The order of the mean loss**, in the internal setting. -/
theorem Nice.order (h : Nice f ψ Θ M) (hΘ : ∀ θ ∈ Θ, θ ∈ Ioo (0:ℝ) 1) (hθ : θ ∈ Θ) (huv : u ≠ v)
    (hd : |v - u| ≤ M) (hs : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ Step f θ ρ η u v) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → ∀ (B : (Fin n → ℝ) → Bins) (τ : ℝ), τ ≤ K/n →
      (∀ X, PilotNear (kernelPilot b X) X (B X) τ) →
      AEStronglyMeasurable (fun X => histLoss f X (B X)) (GeneralPilot.sampleLaw f n) →
      c*(1/(n*b) + b) ≤ ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n ∧
      ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n ≤ C*(1/(n*b) + b) := by
  have hM := h.one_le
  have := h.prob
  have d0 : 0 < (v-u)^2 := by have := sub_ne_zero.2 huv.symm; positivity
  set D := (v-u)^2 with hD
  set β := 1/(1024*M^2) with hβ
  have β0 : 0 < β := by positivity
  have β1 : β ≤ 1/2 := by rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have βM : β*(4*M) = 1/(256*M) := by rw [hβ]; field_simp; ring
  set c₁ := min (1/(512*M)) (β*D/40) with hc₁
  have c₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hC₀ : 0 < M*h.cS + 4 := by have := mul_nonneg h.M_nonneg h.cS_nonneg; linarith
  refine ⟨c₁^2/(6*(M*h.cS+4)), 4*(M*h.cS+4), by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, small_ev one_pos, small_ev (show 0 < 1/(512*M*(M^2+K)) by positivity),
    h.case_noise (show 0 < β*D/40 by positivity), h.case_jump hΘ hθ huv hd hs]
    with b hb0 hb1 hb2 ⟨A, hA, hA1, hA2⟩ ⟨J, hJ, hJ1, hJ2⟩ n hn B τ hτ hB hmeas
  have hb : (0:ℝ) < b := hb0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set r := 1/(n*b) + b with hr
  have r0 : 0 < r := by positivity
  set R := ∫ X : Fin n → ℝ, sqDist (kernelPilot b X) f ∂GeneralPilot.sampleLaw f n with hR
  have hRle : R ≤ (M*h.cS+4)*r := h.risk_le hn hb hb1.le
  obtain ⟨iA, iR, eA⟩ := h.risk_drop hn hb hA
  obtain ⟨iJ, -, eJ⟩ := h.risk_drop hn hb hJ
  let W (X : Fin n → ℝ) : ℝ := (1-β)*histLoss (kernelPilot b X) X A + β*histLoss (kernelPilot b X) X J + K/n
  have iW : Integrable W (GeneralPilot.sampleLaw f n) :=
    ((iA.const_mul _).add (iJ.const_mul _)).add (integrable_const _)
  have fitW (X : Fin n → ℝ) : histLoss (kernelPilot b X) X (B X) ≤ W X := by
    have h1 := (hB X).2 A hA
    have h2 := (hB X).2 J hJ
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-β by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 β0.le
    simp only [W]; linarith
  -- the mean of W
  set x := 1/(n*b) with hx
  have x0 : 0 < x := by positivity
  have eW : ∫ X, W X ∂GeneralPilot.sampleLaw f n ≤ R - c₁*r := by
    have e1 : ∫ X, W X ∂GeneralPilot.sampleLaw f n =
        (1-β)*(∫ X : Fin n → ℝ, histLoss (kernelPilot b X) X A ∂GeneralPilot.sampleLaw f n) +
        β*(∫ X : Fin n → ℝ, histLoss (kernelPilot b X) X J ∂GeneralPilot.sampleLaw f n) + K/n := by
      have j1 : Integrable (fun X : Fin n → ℝ => (1-β)*histLoss (kernelPilot b X) X A) (GeneralPilot.sampleLaw f n) := iA.const_mul _
      have j2 : Integrable (fun X : Fin n → ℝ => β*histLoss (kernelPilot b X) X J) (GeneralPilot.sampleLaw f n) := iJ.const_mul _
      have j3 : Integrable (fun X : Fin n → ℝ => (1-β)*histLoss (kernelPilot b X) X A + β*histLoss (kernelPilot b X) X J)
        (GeneralPilot.sampleLaw f n) := j1.add j2
      simp only [W]
      rw [integral_add j3 (integrable_const _), integral_add j1 j2, integral_const_mul, integral_const_mul]
      simp
    have fA : (noise f b M A + M^2)/n ≤ -(1/(64*M))*x + M^2/n := by
      have := div_le_div_of_nonneg_right hA1 hn'.le
      have e : -(1/(64*M*b))/n = -(1/(64*M))*x := by rw [hx]; field_simp
      rw [add_div]; linarith
    have fJ : (noise f b M J + M^2)/n ≤ 4*M*x + M^2/n := by
      have := div_le_div_of_nonneg_right hJ1 hn'.le
      have e : 4*M/b/n = 4*M*x := by rw [hx]; field_simp
      rw [add_div]; linarith
    have gA : ∫ X : Fin n → ℝ, histLoss (kernelPilot b X) X A ∂GeneralPilot.sampleLaw f n ≤
        R + β*D/40*b - 1/(64*M)*x + M^2/n := by unfold noise at fA; linarith
    have gJ : ∫ X : Fin n → ℝ, histLoss (kernelPilot b X) X J ∂GeneralPilot.sampleLaw f n ≤
        R - D/20*b + 4*M*x + M^2/n := by unfold noise at fJ; linarith
    have hA' := mul_le_mul_of_nonneg_left gA (show 0 ≤ 1-β by linarith)
    have hJ' := mul_le_mul_of_nonneg_left gJ β0.le
    have small : (M^2+K)/n ≤ 1/(512*M)*x := by
      rw [lt_div_iff₀ (by positivity)] at hb2
      rw [hx, one_div_mul_one_div, div_le_div_iff₀ hn' (by positivity)]
      nlinarith
    have s1 : c₁*x ≤ 1/(512*M)*x := mul_le_mul_of_nonneg_right (min_le_left _ _) x0.le
    have s2 : c₁*b ≤ β*D/40*b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
    have s3 : 1/(128*M)*x ≤ (1-β)*(1/(64*M)*x) := by
      have : (1/2)*(1/(64*M)*x) ≤ (1-β)*(1/(64*M)*x) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp; norm_num
    have s4 : β*(4*M*x) = 1/(256*M)*x := by rw [← βM]; ring
    have s5 : 1/(128*M)*x = 4*(1/(512*M)*x) := by field_simp; norm_num
    have s6 : 1/(256*M)*x = 2*(1/(512*M)*x) := by field_simp; norm_num
    have s7 : (1-β)*(β*D/40*b) ≤ β*D/40*b := mul_le_of_le_one_left (by positivity) (by linarith)
    rw [add_div] at small
    rw [e1, hr]
    linarith
  have L0 (X : Fin n → ℝ) : 0 ≤ histLoss f X (B X) := histLoss_nonneg _ _ _
  have up (X : Fin n → ℝ) : histLoss f X (B X) ≤ 2*W X + 2*sqDist (kernelPilot b X) f := by
    have := (h.triangle hb X (B X)).2
    linarith [fitW X]
  have iU : Integrable (fun X => 2*W X + 2*sqDist (kernelPilot b X) f) (GeneralPilot.sampleLaw f n) :=
    (iW.const_mul 2).add (iR.const_mul 2)
  have iL : Integrable (fun X => histLoss f X (B X)) (GeneralPilot.sampleLaw f n) :=
    iU.mono' hmeas (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (L0 X)]; exact up X)
  have W0 : 0 ≤ ∫ X, W X ∂GeneralPilot.sampleLaw f n :=
    integral_nonneg fun X => (histLoss_nonneg _ _ _).trans (fitW X)
  constructor
  · have low := loss_low (E := ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n) W0 (mul_pos c₁0 r0) eW fun l hl => by
      rw [hR, ← integral_const_mul, ← integral_const_mul, ← integral_add (iW.const_mul _) (iL.const_mul _)]
      refine integral_mono iR ((iW.const_mul _).add (iL.const_mul _)) fun X => ?_
      have h1 := (h.triangle hb X (B X)).1 l hl
      have h2 := mul_le_mul_of_nonneg_left (fitW X) (show 0 ≤ 1+l by linarith)
      simp only; linarith
    refine le_trans ?_ low
    have R0 : 0 < R := by have := mul_pos c₁0 r0; linarith
    have e : c₁^2/(6*(M*h.cS+4))*r = (c₁*r)^2/(6*((M*h.cS+4)*r)) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · refine (integral_mono iL iU up).trans ?_
    rw [integral_add (iW.const_mul 2) (iR.const_mul 2), integral_const_mul, integral_const_mul]
    have := mul_pos c₁0 r0
    linarith

end OracleCount.PilotJump
