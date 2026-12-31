import PilotJump.Risk

/-! # A histogram with fixed bins against the kernel estimate

`risk_drop`: the mean squared distance of a histogram with fixed bins from the kernel estimate,
minus the risk of the kernel estimate, is a bias term plus a noise term. The noise term is negative
when the bins are long compared with the bandwidth. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {n : ℕ} {b C M l r s t : ℝ} {f ψ : ℝ → ℝ} {Θ : Finset ℝ} {B : Bins} {e : ℝ × ℝ}

/-- The indicator of a bin. -/
def ind (e : ℝ × ℝ) : ℝ → ℝ := (Ico e.1 e.2).indicator fun _ => 1

theorem prod_le_one {a c : ℝ} (ha : a ≤ 1) (hc : 0 ≤ c) (h : c ≤ 1) : a * c ≤ 1 :=
  (mul_le_of_le_one_left hc ha).trans h

@[fun_prop]
theorem ind_meas (e : ℝ × ℝ) : Measurable (ind e) := measurable_const.indicator measurableSet_Ico

theorem ind_mem (e : ℝ × ℝ) (x : ℝ) : ind e x ∈ Icc (0:ℝ) 1 := by
  simp only [ind, indicator_apply]; split_ifs <;> simp

theorem ind_abs (e : ℝ × ℝ) (x : ℝ) : |ind e x| ≤ 1 := by
  rw [abs_of_nonneg (ind_mem e x).1]; exact (ind_mem e x).2

theorem unit_bd_int {g : ℝ → ℝ} (hg : Measurable g) (h : ∀ x, |g x| ≤ C) : Integrable g unitVol := by
  have := unitVol_isProb
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ h)

theorem unit_Ico (h0 : 0 ≤ e.1) (h : e.1 ≤ e.2) (h1 : e.2 ≤ 1) : ∫ x, ind e x ∂unitVol = e.2 - e.1 := by
  have e1 : ind e =ᵐ[unitVol] (Ioc e.1 e.2).indicator fun _ => 1 :=
    ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc)
  rw [integral_congr_ae e1, unitVol, integral_indicator_const _ measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc h0 h1),
    Real.volume_real_Ioc_of_le h]; simp

/-- **Little mass leaves a bin.** -/
theorem leave (hb : 0 < b) (e : ℝ × ℝ) :
    ∫ x, ind e x * (1 - sm b (ind e) x) ∂unitVol ≤ 2*b := by
  have := unitVol_isProb
  let g (x z : ℝ) : ℝ := ind e x * (1 - ind e (fold (x - b*z)))
  have hg0 (x z : ℝ) : 0 ≤ g x z := mul_nonneg (ind_mem e x).1 (by linarith [(ind_mem e (fold (x - b*z))).2])
  have hg1 (x z : ℝ) : g x z ≤ 1 := prod_le_one (ind_mem e x).2 (by linarith [(ind_mem e (fold (x - b*z))).2])
    (by linarith [(ind_mem e (fold (x - b*z))).1])
  have hm : Measurable fun p : ℝ × ℝ => ind e (fold (p.1 - b*p.2)) :=
    (ind_meas e).comp (fold_meas.comp (by fun_prop))
  have hi : Integrable (Function.uncurry g) (unitVol.prod stdNormal) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun p => ?_)
    · exact ((ind_meas e).comp measurable_fst).mul (measurable_const.sub hm)
    · simp only [Function.uncurry]; rw [Real.norm_of_nonneg (hg0 _ _)]; exact hg1 _ _
  have e1 (x : ℝ) : ind e x * (1 - sm b (ind e) x) = ∫ z, g x z ∂stdNormal := by
    simp only [g]
    rw [integral_const_mul, integral_sub (integrable_const _) (sm_int (ind_meas e) (ind_abs e) b x), sm]; simp
  simp only [e1]
  rw [integral_integral_swap hi]
  have key (s : ℝ) : ∫ x, ind e x * (1 - ind e (fold (x - s))) ∂unitVol ≤ 2*|s| := by
    have hs := abs_nonneg s
    let g1 : ℝ → ℝ := (Icc e.1 (e.1+|s|)).indicator fun _ => 1
    let g2 : ℝ → ℝ := (Icc (e.2-|s|) e.2).indicator fun _ => 1
    have i1 : Integrable g1 unitVol := (integrable_const _).indicator measurableSet_Icc
    have i2 : Integrable g2 unitVol := (integrable_const _).indicator measurableSet_Icc
    have hlen (c d : ℝ) (h : c ≤ d) : ∫ x, (Icc c d).indicator (fun _ => (1:ℝ)) x ∂unitVol ≤ d - c := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, ← Real.volume_real_Icc_of_le h]
      exact ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    have h2 : ∫ x, ind e x * (1 - ind e (fold (x - s))) ∂unitVol ≤ ∫ x, (g1 x + g2 x) ∂unitVol := by
      refine integral_mono_ae ?_ (i1.add i2) ?_
      · refine unit_bd_int (C := 1) ((ind_meas e).mul (measurable_const.sub
          ((ind_meas e).comp (fold_meas.comp (measurable_id.sub_const s))))) fun x => ?_
        have := ind_mem e x; have := ind_mem e (fold (x - s))
        rw [abs_of_nonneg (mul_nonneg (ind_mem e x).1 (by linarith [this.2]))]
        exact prod_le_one (ind_mem e x).2 (by linarith [this.2]) (by linarith [this.1])
      · filter_upwards [unit_ae] with x hx
        have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
        have h3 := fold_lip (x-s) x
        rw [fold_id hx', show x - s - x = -s by ring, abs_neg, abs_le] at h3
        have n1 : 0 ≤ g1 x := indicator_nonneg (fun _ _ => zero_le_one) _
        have n2 : 0 ≤ g2 x := indicator_nonneg (fun _ _ => zero_le_one) _
        by_cases hx1 : x ∈ Ico e.1 e.2
        · by_cases hx2 : fold (x-s) ∈ Ico e.1 e.2
          · have : ind e (fold (x-s)) = 1 := indicator_of_mem hx2 _
            rw [this]; linarith
          · have u1 : ind e x = 1 := indicator_of_mem hx1 _
            have u2 : ind e (fold (x-s)) = 0 := indicator_of_notMem hx2 _
            rw [u1, u2]
            rw [mem_Ico, not_and_or, not_le, not_lt] at hx2
            rcases hx2 with h4 | h4
            · have : g1 x = 1 := indicator_of_mem (show x ∈ Icc _ _ from ⟨hx1.1, by linarith⟩) _
              linarith
            · have : g2 x = 1 := indicator_of_mem (show x ∈ Icc _ _ from ⟨by linarith, hx1.2.le⟩) _
              linarith
        · have u1 : ind e x = 0 := indicator_of_notMem hx1 _
          rw [u1]; linarith
    rw [integral_add i1 i2] at h2
    have := hlen e.1 (e.1+|s|) (by linarith)
    have := hlen (e.2-|s|) e.2 (by linarith)
    linarith
  have h2 : ∫ z, ∫ x, g x z ∂unitVol ∂stdNormal ≤ ∫ z, 2*b*|z| ∂stdNormal := by
    refine integral_mono hi.integral_prod_right (normal_abs_int.const_mul _) fun z => ?_
    refine (key (b*z)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hb]; ring
  rw [integral_const_mul] at h2
  have := mul_le_mul_of_nonneg_left normal_abs (show 0 ≤ 2*b by linarith)
  linarith

/-! ### One column -/

theorem barK_eq (hB : FreePartition B) (he : e ∈ B) (ht : t ∈ Ico e.1 e.2) (x : ℝ) :
    barK B x t = ind e x * (e.2-e.1)⁻¹ := by
  unfold barK
  rw [Finset.sum_eq_single_of_mem e he]
  · simp only [ind, indicator_apply, ht, ite_true]; split_ifs <;> simp
  · intro d hd hde
    have : t ∉ Ico d.1 d.2 := fun h => Set.disjoint_left.1 (hB.disjoint hd he hde) h ht
    simp [indicator_of_notMem this]

theorem sum_bins (hB : FreePartition B) (he : e ∈ B) (ht : t ∈ Ico e.1 e.2) (g : ℝ × ℝ → ℝ) :
    ∑ d ∈ B, ind d t * g d = g e := by
  rw [Finset.sum_eq_single_of_mem e he]
  · simp [ind, indicator_of_mem ht]
  · intro d hd hde
    have : t ∉ Ico d.1 d.2 := fun h => Set.disjoint_left.1 (hB.disjoint hd he hde) h ht
    simp [ind, indicator_of_notMem this]

theorem col_eq (hB : FreePartition B) (hb : 0 < b) (ht : t ∈ Ico (0:ℝ) 1) :
    ∫ x, (barK B x t ^ 2 - 2 * (barK B x t * refKernel b x t)) ∂unitVol =
      ∑ e ∈ B, ind e t * ((1 - 2 * sm b (ind e) t) * (e.2-e.1)⁻¹) := by
  obtain ⟨e, he, hte⟩ := hB.covers t ht
  obtain ⟨p0, p1, p2⟩ := hB.proper e he
  have hp : 0 < e.2 - e.1 := by linarith
  rw [sum_bins hB he hte fun d => (1 - 2 * sm b (ind d) t) * (d.2-d.1)⁻¹]
  simp only [barK_eq hB he hte]
  obtain ⟨C, hC⟩ := ref_bd hb
  have hs : ∫ x, refKernel b x t * ind e x ∂unitVol = sm b (ind e) t := by
    simp only [PilotCv.refKernel_symm hb _ t]
    rw [← unit_int, ref_smooth hb (ind_meas e) (ind_abs e), sm]
  have hkm : Measurable fun x => refKernel b x t * ind e x :=
    (((PilotCv.refKernel_cont hb).uncurry_right t).measurable).mul (ind_meas e)
  have hki : Integrable (fun x => refKernel b x t * ind e x) unitVol :=
    unit_bd_int (C := C) hkm fun x => by
      rw [abs_mul]
      exact (mul_le_mul (hC x t) (ind_abs e x) (abs_nonneg _) ((abs_nonneg _).trans (hC x t))).trans_eq (mul_one _)
  have hii : Integrable (ind e) unitVol := unit_bd_int (ind_meas e) (ind_abs e)
  have e1 (x : ℝ) : (ind e x * (e.2-e.1)⁻¹)^2 - 2*(ind e x * (e.2-e.1)⁻¹ * refKernel b x t) =
      ((e.2-e.1)⁻¹)^2 * ind e x - 2*(e.2-e.1)⁻¹ * (refKernel b x t * ind e x) := by
    have : ind e x ^ 2 = ind e x := by simp only [ind, indicator_apply]; split_ifs <;> simp
    rw [mul_pow, this]; ring
  simp only [e1]
  rw [integral_sub (hii.const_mul _) (hki.const_mul _), integral_const_mul, integral_const_mul, hs,
    unit_Ico p0 p1.le p2]
  field_simp

/-! ### The comparison -/

/-- The mean of the histogram with bins B. -/
def barF (f : ℝ → ℝ) (B : Bins) (x : ℝ) : ℝ := ∫ t, barK B x t ∂densLaw f

/-- The change of the bias term. -/
def biasGap (f : ℝ → ℝ) (b : ℝ) (B : Bins) : ℝ :=
  ∫ x, ((barF f B x - sm b f x)^2 - (sm b f x - f x)^2) ∂unitVol

/-- **The histogram with bins B against the kernel estimate.** -/
theorem Nice.risk_drop (h : Nice f ψ Θ M) (hn : 0 < n) (hb : 0 < b) (hB : FreePartition B) :
    Integrable (fun X : Fin n → ℝ => histLoss (kernelPilot b X) X B) (GeneralPilot.sampleLaw f n) ∧
    Integrable (fun X : Fin n → ℝ => sqDist (kernelPilot b X) f) (GeneralPilot.sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, histLoss (kernelPilot b X) X B ∂GeneralPilot.sampleLaw f n ≤
      ∫ X : Fin n → ℝ, sqDist (kernelPilot b X) f ∂GeneralPilot.sampleLaw f n + biasGap f b B +
        (∑ e ∈ B, (4*M*b - ∫ x, ind e x * f x ∂unitVol) * (e.2-e.1)⁻¹ + M^2)/n := by
  have := unitVol_isProb
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨C₁, hC₁⟩ := barK_bd B
  obtain ⟨C₂, hC₂⟩ := ref_bd hb
  have mA := barK_meas B
  have mk : Measurable (Function.uncurry (refKernel b)) := (PilotCv.refKernel_cont hb).measurable
  have c1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 0)
  have c2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 0)
  -- the two risks
  obtain ⟨i1, e1⟩ := lin_risk (P := densLaw f) (w := fun x t => barK B x t - refKernel b x t) (c := fun _ => 0)
    (C := C₁+C₂) (M := 0) hn (mA.sub mk) (fun x t => (abs_sub _ _).trans (add_le_add (hC₁ x t) (hC₂ x t)))
    measurable_const (by simp)
  obtain ⟨i2, e2⟩ := lin_risk (P := densLaw f) (w := refKernel b) (c := f) hn mk hC₂ h.meas h.abs_bd
  have l1 (X : Fin n → ℝ) : histLoss (kernelPilot b X) X B =
      ∫ x, ((∑ i, (barK B x (X i) - refKernel b x (X i)))/n - 0)^2 ∂unitVol := by
    rw [histLoss, unit_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [histogram_barK, kernelPilot, Finset.sum_sub_distrib, sub_zero, sub_div]
  have l2 (X : Fin n → ℝ) : sqDist (kernelPilot b X) f = ∫ x, ((∑ i, refKernel b x (X i))/n - f x)^2 ∂unitVol := by
    rw [sqDist, unit_int]; rfl
  simp only [l1, l2]
  refine ⟨i1, i2, ?_⟩
  rw [e1, e2]
  -- measurability and bounds
  have sA (x : ℝ) : Integrable (barK B x) (densLaw f) :=
    Integrable.of_bound (mA.comp measurable_prodMk_left).aestronglyMeasurable C₁ (ae_of_all _ (hC₁ x))
  have sk (x : ℝ) : Integrable (refKernel b x) (densLaw f) :=
    Integrable.of_bound (mk.comp measurable_prodMk_left).aestronglyMeasurable C₂ (ae_of_all _ (hC₂ x))
  let G (x t : ℝ) : ℝ := barK B x t ^ 2 - 2 * (barK B x t * refKernel b x t)
  have mG : Measurable (Function.uncurry G) := (mA.pow_const 2).sub ((mA.mul mk).const_mul 2)
  have bG (x t : ℝ) : |G x t| ≤ C₁^2 + 2*(C₁*C₂) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC₁ x t) 2
    · rw [abs_mul, abs_two, abs_mul]
      have := mul_le_mul (hC₁ x t) (hC₂ x t) (abs_nonneg _) c1
      linarith
  have sG (x : ℝ) : Integrable (G x) (densLaw f) :=
    Integrable.of_bound (mG.comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ (bG x))
  have sk2 (x : ℝ) : Integrable (fun t => refKernel b x t ^ 2) (densLaw f) :=
    Integrable.of_bound ((mk.pow_const 2).comp measurable_prodMk_left).aestronglyMeasurable (C₂^2)
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; simp only [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC₂ x t) 2)
  have hiG : Integrable (Function.uncurry G) (unitVol.prod (densLaw f)) :=
    Integrable.of_bound mG.aestronglyMeasurable _ (ae_of_all _ fun p => bG p.1 p.2)
  have hsm (x : ℝ) := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b x
  have msm := sm_meas h.meas b
  have mF : Measurable (barF f B) := (mA.stronglyMeasurable.integral_prod_right (ν := densLaw f)).measurable
  have bF (x : ℝ) : |barF f B x| ≤ C₁ := by
    have := norm_integral_le_of_norm_le_const (μ := densLaw f) (f := fun t => barK B x t) (C := C₁) (ae_of_all _ (hC₁ x))
    simpa [barF] using this
  have hM := h.M_nonneg
  -- pointwise
  have q2 : Measurable fun x => ∫ t, refKernel b x t ^ 2 ∂densLaw f :=
    ((mk.pow_const 2).stronglyMeasurable.integral_prod_right (ν := densLaw f)).measurable
  have qG : Integrable (fun x => ∫ t, G x t ∂densLaw f) unitVol := hiG.integral_prod_left
  have ptw (x : ℝ) : ((∫ t, (barK B x t - refKernel b x t) ∂densLaw f) - 0)^2 +
        ((∫ t, (barK B x t - refKernel b x t)^2 ∂densLaw f) -
          (∫ t, (barK B x t - refKernel b x t) ∂densLaw f)^2)/n ≤
      ((∫ t, refKernel b x t ∂densLaw f) - f x)^2 +
        ((∫ t, refKernel b x t ^ 2 ∂densLaw f) - (∫ t, refKernel b x t ∂densLaw f)^2)/n +
      (((barF f B x - sm b f x)^2 - (sm b f x - f x)^2) + ((∫ t, G x t ∂densLaw f) + M^2)/n) := by
    have a1 : ∫ t, (barK B x t - refKernel b x t) ∂densLaw f = barF f B x - sm b f x := by
      rw [integral_sub (sA x) (sk x), h.mean_ref hb, barF]
    have a2 : ∫ t, (barK B x t - refKernel b x t)^2 ∂densLaw f =
        (∫ t, G x t ∂densLaw f) + ∫ t, refKernel b x t ^ 2 ∂densLaw f := by
      rw [← integral_add (sG x) (sk2 x)]
      exact integral_congr_ae (ae_of_all _ fun t => by simp only [G]; ring)
    rw [a1, a2, h.mean_ref hb]
    have : sm b f x ^ 2 ≤ M^2 := pow_le_pow_left₀ (hsm x).1 (hsm x).2 2
    have h3 : ((∫ t, G x t ∂densLaw f) + (∫ t, refKernel b x t ^ 2 ∂densLaw f) - (barF f B x - sm b f x)^2)/n ≤
        ((∫ t, refKernel b x t ^ 2 ∂densLaw f) - sm b f x ^ 2)/n + ((∫ t, G x t ∂densLaw f) + M^2)/n := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      nlinarith [sq_nonneg (barF f B x - sm b f x)]
    linarith
  have bd2 (x : ℝ) : |∫ t, refKernel b x t ^ 2 ∂densLaw f| ≤ C₂^2 := by
    have := norm_integral_le_of_norm_le_const (μ := densLaw f) (f := fun t => refKernel b x t ^ 2) (C := C₂^2)
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC₂ x t) 2)
    simpa using this
  have sq_int {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) : Integrable (fun x => g x ^ 2) unitVol :=
    unit_bd_int (C := C^2) (hg.pow_const 2) fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have asm (x : ℝ) : |sm b f x| ≤ M := by rw [abs_of_nonneg (hsm x).1]; exact (hsm x).2
  have j1 : Integrable (fun x => (sm b f x - f x)^2) unitVol :=
    sq_int (C := M+M) (msm.sub h.meas) fun x => (abs_sub _ _).trans (add_le_add (asm x) (h.abs_bd x))
  have j2 : Integrable (fun x => (barF f B x - sm b f x)^2) unitVol :=
    sq_int (C := C₁+M) (mF.sub msm) fun x => (abs_sub _ _).trans (add_le_add (bF x) (asm x))
  have j3 : Integrable (fun x => ((∫ t, refKernel b x t ^ 2 ∂densLaw f) - sm b f x ^ 2)/n) unitVol :=
    ((unit_bd_int q2 bd2).sub (sq_int msm asm)).div_const _
  have j4 : Integrable (fun x => ((∫ t, refKernel b x t ∂densLaw f) - f x)^2 +
        ((∫ t, refKernel b x t ^ 2 ∂densLaw f) - (∫ t, refKernel b x t ∂densLaw f)^2)/n) unitVol := by
    simp only [h.mean_ref hb]; exact j1.add j3
  have j5 : Integrable (fun x => (barF f B x - sm b f x)^2 - (sm b f x - f x)^2) unitVol := j2.sub j1
  have j6 : Integrable (fun x => ((∫ t, G x t ∂densLaw f) + M^2)/n) unitVol :=
    (qG.add (integrable_const _)).div_const _
  have j7 : Integrable (fun x => ((barF f B x - sm b f x)^2 - (sm b f x - f x)^2) +
      ((∫ t, G x t ∂densLaw f) + M^2)/n) unitVol := j5.add j6
  have step := integral_mono_of_nonneg (μ := unitVol) (ae_of_all _ fun x => ?_) (j4.add j7) (ae_of_all _ ptw)
  · refine step.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add j4 j7, integral_add j5 j6, integral_div, integral_add qG (integrable_const _),
      integral_integral_swap hiG]
    have fin : ∫ t, ∫ x, G x t ∂unitVol ∂densLaw f ≤
        ∑ e ∈ B, (4*M*b - ∫ x, ind e x * f x ∂unitVol) * (e.2-e.1)⁻¹ := by
      rw [h.law]
      have e3 : ∀ᵐ t ∂unitVol, f t * ∫ x, G x t ∂unitVol =
          ∑ e ∈ B, f t * (ind e t * ((1 - 2 * sm b (ind e) t) * (e.2-e.1)⁻¹)) := by
        have h1 : ∀ᵐ t ∂unitVol, t ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
        filter_upwards [unit_ae, h1] with t ht ht1
        rw [col_eq hB hb ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩, Finset.mul_sum]
      rw [integral_congr_ae e3]
      have ms (e : ℝ × ℝ) := sm_meas (ind_meas e) b
      have bs (e : ℝ × ℝ) (x : ℝ) := sm_mem (ind_meas e) (ind_mem e) b x
      have fi (e : ℝ × ℝ) : Integrable (fun t => ind e t * f t) unitVol :=
        unit_bd_int (C := M) ((ind_meas e).mul h.meas) fun t => by
          rw [abs_mul]
          exact (mul_le_mul (ind_abs e t) (h.abs_bd t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have li (e : ℝ × ℝ) : Integrable (fun t => ind e t * (1 - sm b (ind e) t)) unitVol :=
        unit_bd_int (C := 1) ((ind_meas e).mul (measurable_const.sub (ms e))) fun t => by
          rw [abs_of_nonneg (mul_nonneg (ind_mem e t).1 (by linarith [(bs e t).2]))]
          exact prod_le_one (ind_mem e t).2 (by linarith [(bs e t).2]) (by linarith [(bs e t).1])
      have wi (e : ℝ × ℝ) : Integrable (fun t => f t * (ind e t * ((1 - 2 * sm b (ind e) t) * (e.2-e.1)⁻¹))) unitVol := by
        have k1 : Integrable (fun t => (1 - 2 * sm b (ind e) t) * (ind e t * f t)) unitVol :=
          (fi e).bdd_mul (c := 1) (measurable_const.sub ((ms e).const_mul 2)).aestronglyMeasurable
            (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(bs e t).1, (bs e t).2])
        exact (k1.mul_const (e.2-e.1)⁻¹).congr (ae_of_all _ fun t => by ring)
      rw [integral_finsetSum _ fun e _ => wi e]
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨p0, p1, p2⟩ := hB.proper e he
      have hp : 0 ≤ (e.2 - e.1)⁻¹ := inv_nonneg.2 (by linarith)
      have k2 : ∫ t, f t * (ind e t * ((1 - 2 * sm b (ind e) t) * (e.2-e.1)⁻¹)) ∂unitVol ≤
          ∫ t, (2*M*(ind e t * (1 - sm b (ind e) t)) - ind e t * f t) * (e.2-e.1)⁻¹ ∂unitVol := by
        refine integral_mono (wi e) ((((li e).const_mul _).sub (fi e)).mul_const _) fun t => ?_
        have k3 : 0 ≤ ind e t * (1 - sm b (ind e) t) := mul_nonneg (ind_mem e t).1 (by linarith [(bs e t).2])
        have k4 := mul_le_mul_of_nonneg_right (h.le t) k3
        have k5 : f t * (ind e t * (1 - 2 * sm b (ind e) t)) ≤
            2*M*(ind e t * (1 - sm b (ind e) t)) - ind e t * f t := by linarith
        have := mul_le_mul_of_nonneg_right k5 hp
        simp only
        linarith
      refine k2.trans ?_
      rw [integral_mul_const, integral_sub ((li e).const_mul _) (fi e), integral_const_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp
      have := mul_le_mul_of_nonneg_left (leave hb e) (show 0 ≤ 2*M by linarith)
      linarith
    have := div_le_div_of_nonneg_right (add_le_add fin (le_refl (M^2))) hn'.le
    simp only [integral_const, probReal_univ, one_smul]
    unfold biasGap
    linarith
  · -- the variance is nonnegative
    have k1 : MemLp (fun t => barK B x t - refKernel b x t) 2 (densLaw f) :=
      MemLp.of_bound ((mA.sub mk).comp measurable_prodMk_left).aestronglyMeasurable (C₁+C₂)
        (ae_of_all _ fun t => (abs_sub _ _).trans (add_le_add (hC₁ x t) (hC₂ x t)))
    have k2 := variance_nonneg (fun t => barK B x t - refKernel b x t) (densLaw f)
    rw [variance_eq_sub k1] at k2
    exact add_nonneg (sq_nonneg _) (div_nonneg k2 hn'.le)

end OracleCount.PilotJump
