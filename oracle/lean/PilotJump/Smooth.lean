import PilotJump.Fold

/-! # Densities with jumps, and what smoothing does to them

`Nice` collects what the proof uses of the density: it is bounded, and between two points without a
jump in between it moves by at most the integral of ψ. Smoothing with bandwidth b moves such a
density by a multiple of b in L¹ (`sm_error`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {b x y z M r s : ℝ} {u f ψ : ℝ → ℝ} {Θ : Finset ℝ}

/-! ### The normal law -/

theorem normal_abs_int : Integrable (fun z => |z|) stdNormal := by
  have h : MemLp id 2 stdNormal := memLp_id_gaussianReal 2
  exact (h.integrable one_le_two).abs

theorem normal_abs : ∫ z, |z| ∂stdNormal ≤ 1 := by
  have h : MemLp id 2 stdNormal := memLp_id_gaussianReal 2
  have h2 : Integrable (fun z : ℝ => z^2) stdNormal := h.integrable_sq
  have h1 : ∫ z, |z| ∂stdNormal ≤ ∫ z, (1/2 + 1/2 * z^2) ∂stdNormal :=
    integral_mono normal_abs_int ((integrable_const _).add (h2.const_mul _)) fun z => by
      simp only; nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const_mul, normal_sq] at h1
  simp at h1; linarith

/-- The mass of a short interval around 0. -/
theorem normal_near (hs : 0 ≤ s) : stdNormal.real {z | |z| ≤ s} ≤ 0.8 * s := by
  have e : {z : ℝ | |z| ≤ s} = Icc (-s) s := by ext z; simp [abs_le]
  rw [e, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have h1 (z : ℝ) : gaussianPDFReal 0 1 z ≤ 0.4 := by
    unfold gaussianPDFReal
    have h2 : (2.5:ℝ) ≤ √(2*Real.pi*(1:NNReal)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := Real.pi_gt_d2
      push_cast; norm_num; linarith
    calc _ ≤ (2.5:ℝ)⁻¹ * 1 := by
          refine mul_le_mul (inv_anti₀ (by norm_num) h2) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le (by norm_num)
          have := sq_nonneg (z-0)
          push_cast; linarith
      _ = 0.4 := by norm_num
  calc ∫ z in Icc (-s) s, gaussianPDFReal 0 1 z ≤ ∫ _ in Icc (-s) s, (0.4:ℝ) :=
        setIntegral_mono (integrable_gaussianPDFReal _ _).integrableOn (integrableOn_const (by simp)) h1
    _ = 0.8 * s := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring

theorem normal_far (hs : 0 < s) : stdNormal.real {z | s ≤ |z|} ≤ 1/s := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z : ℝ => abs_nonneg z) normal_abs_int s
  rw [le_div_iff₀ hs, mul_comm]
  exact h.trans normal_abs

/-! ### Smoothing -/

/-- The smoothed function: the mean of u at x - bZ, reflected onto [0,1]. -/
def sm (b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, u (fold (x - b*z)) ∂stdNormal

theorem sm_int (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (b x : ℝ) :
    Integrable (fun z => u (fold (x - b*z))) stdNormal :=
  Integrable.of_bound (hu.comp (fold_meas.comp (by fun_prop))).aestronglyMeasurable M (ae_of_all _ fun _ => hM _)

theorem sm_meas (hu : Measurable u) (b : ℝ) : Measurable (sm b u) := by
  have h : Measurable (Function.uncurry fun x z : ℝ => u (fold (x - b*z))) :=
    hu.comp (fold_meas.comp (by fun_prop))
  exact (h.stronglyMeasurable.integral_prod_right (ν := stdNormal)).measurable

theorem sm_mem {a c : ℝ} (hu : Measurable u) (h : ∀ x, u x ∈ Icc a c) (b x : ℝ) : sm b u x ∈ Icc a c := by
  have hM (x) : |u x| ≤ max |a| |c| := abs_le_max_abs_abs (h x).1 (h x).2
  have h1 := integral_mono (integrable_const a) (sm_int hu hM b x) fun z => (h _).1
  have h2 := integral_mono (sm_int hu hM b x) (integrable_const c) fun z => (h _).2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-! ### The class of densities -/

/-- What the proof uses of the density. -/
structure Nice (f ψ : ℝ → ℝ) (Θ : Finset ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  mass : ∫ x in (0:ℝ)..1, f x = 1
  slope_nonneg : ∀ x, 0 ≤ ψ x
  slope_int : Integrable ψ
  slope_sq : Integrable fun x => ψ x ^ 2
  move : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → (∀ θ ∈ Θ, θ ∉ Icc x y) → |f y - f x| ≤ ∫ t in Ioc x y, ψ t

namespace Nice

theorem M_nonneg (h : Nice f ψ Θ M) : 0 ≤ M := (h.nonneg 0).trans (h.le 0)

theorem abs_bd (h : Nice f ψ Θ M) (x : ℝ) : |f x| ≤ M := by rw [abs_of_nonneg (h.nonneg x)]; exact h.le x

theorem diff_le (h : Nice f ψ Θ M) (x y : ℝ) : |f x - f y| ≤ M :=
  abs_sub_le_of_nonneg_of_le (h.nonneg _) (h.le _) (h.nonneg _) (h.le _)

/-- The constant of the shift. -/
def cS (_ : Nice f ψ Θ M) : ℝ := 2 * (∫ t, ψ t) + 2 * M * Θ.card

theorem cS_nonneg (h : Nice f ψ Θ M) : 0 ≤ h.cS := by
  have := h.M_nonneg
  have := integral_nonneg h.slope_nonneg (μ := volume)
  unfold cS; positivity

theorem move_le (h : Nice f ψ Θ M) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hr : |y - x| ≤ r) :
    |f y - f x| ≤ (∫ t, (Icc (x-r) (x+r)).indicator ψ t) +
      ∑ θ ∈ Θ, (Icc (θ-r) (θ+r)).indicator (fun _ => M) x := by
  have hM := h.M_nonneg
  have h0 : 0 ≤ ∫ t, (Icc (x-r) (x+r)).indicator ψ t :=
    integral_nonneg fun t => indicator_nonneg (fun _ _ => h.slope_nonneg _) _
  have h1 : ∀ θ ∈ Θ, 0 ≤ (Icc (θ-r) (θ+r)).indicator (fun _ => M) x := fun θ _ =>
    indicator_nonneg (fun _ _ => hM) _
  rw [_root_.abs_le] at hr
  by_cases hθ : ∃ θ ∈ Θ, θ ∈ Icc (x-r) (x+r)
  · obtain ⟨θ, hθ, h2⟩ := hθ
    have h3 := Finset.single_le_sum h1 hθ
    rw [indicator_of_mem (by constructor <;> linarith [h2.1, h2.2])] at h3
    linarith [h.diff_le y x]
  · push Not at hθ
    have h2 := Finset.sum_nonneg h1
    rw [integral_indicator measurableSet_Icc]
    have mono (c d : ℝ) (hc : x - r ≤ c) (hd : d ≤ x + r) :
        ∫ t in Ioc c d, ψ t ≤ ∫ t in Icc (x-r) (x+r), ψ t :=
      setIntegral_mono_set h.slope_int.integrableOn (ae_of_all _ h.slope_nonneg)
        (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rcases le_total x y with hxy | hxy
    · have := h.move x y hx.1 hxy hy.2 fun θ hm h3 => hθ θ hm ⟨by linarith [h3.1], by linarith [h3.2]⟩
      linarith [mono x y (by linarith) (by linarith)]
    · have := h.move y x hy.1 hxy hx.2 fun θ hm h3 => hθ θ hm ⟨by linarith [h3.1], by linarith [h3.2]⟩
      rw [abs_sub_comm] at this
      linarith [mono y x (by linarith) (by linarith)]

theorem comp_meas (h : Nice f ψ Θ M) (z : ℝ) : Measurable fun x => |f (fold (x - z)) - f x| := by
  have := h.meas
  have h1 : Measurable fun x => f (fold (x - z)) := this.comp (fold_meas.comp (measurable_id.sub_const z))
  exact continuous_abs.measurable.comp (h1.sub this)

/-- **A shift by z moves f by a multiple of z in L¹.** -/
theorem shift (h : Nice f ψ Θ M) (z : ℝ) :
    ∫ x, |f (fold (x - z)) - f x| ∂unitVol ≤ h.cS * |z| := by
  have := unitVol_isProb
  set r := |z| with hr
  have hr0 : 0 ≤ r := abs_nonneg z
  have hM := h.M_nonneg
  let g (x t : ℝ) : ℝ := (Icc (x-r) (x+r)).indicator ψ t
  have hgi : Integrable (Function.uncurry g) (unitVol.prod volume) := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 - r ≤ p.2 ∧ p.2 ≤ p.1 + r} :=
      (measurableSet_le (f := fun p : ℝ × ℝ => p.1 - r) (g := fun p => p.2) (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (f := fun p : ℝ × ℝ => p.2) (g := fun p => p.1 + r) (by fun_prop) (by fun_prop))
    have h1 : Integrable (fun p : ℝ × ℝ => ψ p.2) (unitVol.prod volume) := h.slope_int.comp_snd _
    exact (h1.indicator hS).congr (ae_of_all _ fun p => rfl)
  have hs (θ : ℝ) : Integrable ((Icc (θ-r) (θ+r)).indicator fun _ => M) unitVol :=
    (integrable_const M).indicator measurableSet_Icc
  have hlen (θ : ℝ) : unitVol.real (Icc (θ-r) (θ+r)) ≤ 2*r := by
    have h1 : unitVol.real (Icc (θ-r) (θ+r)) ≤ volume.real (Icc (θ-r) (θ+r)) :=
      ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1; linarith
  have h1 : ∫ x, |f (fold (x - z)) - f x| ∂unitVol ≤ ∫ x, ((∫ t, g x t) +
      ∑ θ ∈ Θ, (Icc (θ-r) (θ+r)).indicator (fun _ => M) x) ∂unitVol := by
    refine integral_mono_ae ?_ (hgi.integral_prod_left.add (integrable_finsetSum _ fun θ _ => hs θ)) ?_
    · exact Integrable.of_bound (h.comp_meas z).aestronglyMeasurable M
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_abs]; exact h.diff_le _ _)
    · filter_upwards [unit_ae] with x hx
      have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
      refine h.move_le hx' (fold_mem _) ?_
      have := fold_lip (x-z) x
      rw [fold_id hx'] at this
      refine this.trans (le_of_eq ?_)
      rw [show x - z - x = -z by ring, abs_neg]
  refine h1.trans ?_
  have hsum : Integrable (fun x => ∑ θ ∈ Θ, (Icc (θ-r) (θ+r)).indicator (fun _ => M) x) unitVol :=
    integrable_finsetSum _ fun θ _ => hs θ
  have hgl : Integrable (fun x => ∫ t, g x t) unitVol := hgi.integral_prod_left
  rw [integral_add hgl hsum, integral_finsetSum _ fun θ _ => hs θ,
    integral_integral_swap hgi]
  have h2 : ∫ t, ∫ x, g x t ∂unitVol ≤ ∫ t, 2*r*ψ t := by
    refine integral_mono hgi.integral_prod_right (h.slope_int.const_mul _) fun t => ?_
    have e : (fun x => g x t) = (Icc (t-r) (t+r)).indicator fun _ => ψ t := by
      funext x
      simp only [g, indicator_apply, mem_Icc]
      congr 1
      exact propext ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    simp only [e]
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hlen t) (h.slope_nonneg t)
  have h3 : ∑ θ ∈ Θ, ∫ x, (Icc (θ-r) (θ+r)).indicator (fun _ => M) x ∂unitVol ≤ Θ.card * (2*r*M) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun θ _ => ?_
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hlen θ) hM
  rw [integral_const_mul] at h2
  unfold cS
  linarith

/-- **Smoothing with bandwidth b moves f by a multiple of b in L¹.** -/
theorem sm_error (h : Nice f ψ Θ M) (hb : 0 < b) :
    ∫ x, |sm b f x - f x| ∂unitVol ≤ h.cS * b := by
  have := unitVol_isProb
  have hi : Integrable (Function.uncurry fun x z : ℝ => |f (fold (x - b*z)) - f x|) (unitVol.prod stdNormal) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) M (ae_of_all _ fun p => ?_)
    · have h1 : Measurable fun p : ℝ × ℝ => f (fold (p.1 - b*p.2)) :=
        h.meas.comp (fold_meas.comp (by fun_prop))
      exact continuous_abs.measurable.comp (h1.sub (h.meas.comp measurable_fst))
    · simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_abs]; exact h.diff_le _ _
  have h1 : ∫ x, |sm b f x - f x| ∂unitVol ≤ ∫ x, ∫ z, |f (fold (x - b*z)) - f x| ∂stdNormal ∂unitVol := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi.integral_prod_left
      (ae_of_all _ fun x => ?_)
    have e : sm b f x - f x = ∫ z, (f (fold (x - b*z)) - f x) ∂stdNormal := by
      rw [integral_sub (sm_int h.meas h.abs_bd b x) (integrable_const _), sm]; simp
    simp only [e]
    exact abs_integral_le_integral_abs
  refine h1.trans ?_
  rw [integral_integral_swap hi]
  have h2 : ∫ z, ∫ x, |f (fold (x - b*z)) - f x| ∂unitVol ∂stdNormal ≤ ∫ z, h.cS*b*|z| ∂stdNormal := by
    refine integral_mono hi.integral_prod_right (normal_abs_int.const_mul _) fun z => ?_
    refine (h.shift (b*z)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hb]; ring
  rw [integral_const_mul] at h2
  have := mul_le_mul_of_nonneg_left normal_abs (mul_nonneg h.cS_nonneg hb.le)
  linarith

end Nice
end OracleCount.PilotJump
