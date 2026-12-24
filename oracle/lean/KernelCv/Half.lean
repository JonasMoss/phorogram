module

public import KernelCv.Line

/-! # The cross-validated pilot on the half-line

The kernel is reflected at 0. Then the estimate at x ≥ 0 is the estimate on the line for the even
function f(|x|), which is in H¹(ℝ) for every f in H¹[0,∞), also if f(0) > 0. So the bias bound on
the line applies. `half_cv_pilot`: the risk is o(n^{-2/3}) for every density in H¹[0,∞). A histogram
needs in addition the transfer from a pilot on [0,∞), which is not in this library. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot

variable {k f : ℝ → ℝ} {b : ℝ}

instance : SFinite halfVol := by unfold halfVol; infer_instance

theorem halfVol_ioi : halfVol = volume.restrict (Ioi 0) :=
  (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm

theorem half_ae : ∀ᵐ x ∂halfVol, 0 ≤ x := ae_restrict_mem measurableSet_Ici

/-! ### Folding the line -/

theorem fold_lintegral {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, (g t + g (-t)) ∂halfVol = ∫⁻ t, g t := by
  have h1 : ∫⁻ t in Ioi (0:ℝ), g (-t) = ∫⁻ t in Iio (0:ℝ), g t := by
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Iio (a := (0:ℝ))) hg
    rw [← h2]
    congr 2
    ext x; simp
  rw [lintegral_add_left hg, halfVol, setLIntegral_congr (f := fun t => g (-t)) Ioi_ae_eq_Ici.symm,
    h1, add_comm]
  have h3 := lintegral_add_compl (μ := volume) g (measurableSet_Iio (a := (0:ℝ)))
  rwa [compl_Iio] at h3

theorem fold_integral {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ t, (g t + g (-t)) ∂halfVol = ∫ t, g t := by
  rw [halfVol, integral_add hg.restrict hg.comp_neg.restrict, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi, integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn]

/-! ### The even extension -/

/-- The even extension of f. -/
def evenExt (f : ℝ → ℝ) (x : ℝ) : ℝ := f |x|

/-- The slope of the even extension. -/
def oddSlope (f : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then deriv f x else -deriv f (-x)

theorem evenExt_eq {x : ℝ} (hx : 0 ≤ x) : evenExt f x = f x := by rw [evenExt, abs_of_nonneg hx]

theorem evenExt_neg (x : ℝ) : evenExt f (-x) = evenExt f x := by rw [evenExt, abs_neg, evenExt]

theorem evenExt_ae (f : ℝ → ℝ) : ∀ᵐ x ∂halfVol, evenExt f x = f x :=
  half_ae.mono fun _ hx => evenExt_eq hx

theorem oddSlope_meas (f : ℝ → ℝ) : Measurable (oddSlope f) :=
  Measurable.ite measurableSet_Ici (measurable_deriv f)
    ((measurable_deriv f).comp measurable_neg).neg

theorem integrable_even {g : ℝ → ℝ} (hg : IntegrableOn g (Ici 0)) :
    Integrable fun x => g |x| := by
  have h1 : IntegrableOn (fun x => g |x|) (Ici 0) :=
    hg.congr_fun (fun x hx => by rw [abs_of_nonneg hx]) measurableSet_Ici
  have h2 : IntegrableOn (fun x => g |x|) (Iic 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x => g |x|) (s := Ici 0)
    refine (this.mpr h1).congr_fun (fun x _ => by simp) ?_ |>.mono_set fun x hx => ?_
    · exact measurable_neg measurableSet_Ici
    · simpa using hx
  have h3 := h2.union h1
  rwa [Iic_union_Ici, integrableOn_univ] at h3

theorem oddSlope_memLp (h : HalfH1 f) : MemLp (oddSlope f) 2 volume := by
  refine (memLp_two_iff_integrable_sq (oddSlope_meas f).aestronglyMeasurable).mpr ?_
  refine (integrable_even h.deriv_sq).congr (ae_of_all _ fun x => ?_)
  rcases le_or_gt 0 x with hx | hx
  · simp only [oddSlope, ite_eq_left hx, abs_of_nonneg hx]
  · simp only [oddSlope, ite_eq_right hx.not_ge, abs_of_neg hx, neg_sq]

theorem oddSlope_int (h : HalfH1 f) (x y : ℝ) : IntervalIntegrable (oddSlope f) volume x y :=
  (((oddSlope_memLp h).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

theorem oddSlope_pos (h : HalfH1 f) {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in (0:ℝ)..y, oddSlope f t = f y - f 0 := by
  rw [← (h.ac y hy).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hy] at ht
  exact ite_eq_left ht.1

theorem evenExt_zero_ftc (h : HalfH1 f) (y : ℝ) :
    ∫ t in (0:ℝ)..y, oddSlope f t = evenExt f y - f 0 := by
  rcases le_total 0 y with hy | hy
  · rw [oddSlope_pos h hy, evenExt_eq hy]
  · have h1 := oddSlope_pos h (neg_nonneg.mpr hy)
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := -y) fun t => oddSlope f t
    rw [neg_zero, neg_neg] at h2
    have h4 := intervalIntegral.integral_symm (μ := volume) (f := oddSlope f) y 0
    have h3 : ∫ t in (0:ℝ)..-y, oddSlope f (-t) = -∫ t in (0:ℝ)..-y, oddSlope f t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [uIoc_of_le (by linarith)] at ht
      rw [oddSlope, ite_eq_right (by linarith [ht.1]), neg_neg, oddSlope, ite_eq_left ht.1.le]
    rw [evenExt, abs_of_nonpos hy]
    linarith

/-- The even extension is in H¹(ℝ). -/
theorem evenExt_pair (h : HalfH1 f) : SlopePair (evenExt f) (oddSlope f) := by
  have hftc (x y : ℝ) : evenExt f y - evenExt f x = ∫ t in x..y, oddSlope f t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (oddSlope_int h 0 x)
      (oddSlope_int h x y)
    rw [evenExt_zero_ftc h, evenExt_zero_ftc h] at h1
    linarith
  have hc : Continuous (evenExt f) := by
    refine ((intervalIntegral.continuous_primitive (oddSlope_int h) 0).const_add (f 0)).congr
      fun y => ?_
    rw [evenExt_zero_ftc h]; ring
  exact ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (integrable_even h.sq),
    oddSlope_meas f, oddSlope_memLp h, hftc⟩

/-! ### The law -/

theorem halfLaw_even (f : ℝ → ℝ) :
    halfLaw f = halfVol.withDensity fun x => ENNReal.ofReal (evenExt f x) :=
  withDensity_congr_ae ((evenExt_ae f).mono fun x hx => by simp only [hx])

theorem halfLaw_prob (h : HalfH1 f) : IsProbabilityMeasure (halfLaw f) := by
  have hi : IntegrableOn f (Ici 0) := by
    by_contra h0
    have h1 := h.total
    rw [integral_undef h0] at h1
    exact zero_ne_one h1
  constructor
  rw [halfLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (half_ae.mono fun x hx => h.nonneg x hx), h.total,
    ENNReal.ofReal_one]

/-! ### The reflected kernel -/

theorem reflected_joint (hk : SymKernel k) (b : ℝ) :
    Measurable (Function.uncurry (reflected k b)) :=
  (scaled_joint hk b).add
    ((scaled_joint hk b).comp (measurable_fst.prodMk measurable_snd.neg))

theorem reflected_nonneg (hk : SymKernel k) (hb : 0 < b) (x t : ℝ) : 0 ≤ reflected k b x t :=
  add_nonneg (scaled_nonneg hk hb _ _) (scaled_nonneg hk hb _ _)

theorem scaled_neg_neg (hk : SymKernel k) (b x t : ℝ) : scaled k b (-x) t = scaled k b x (-t) := by
  rw [scaled, ← hk.even, scaled]
  congr 2; ring

theorem reflected_symm (hk : SymKernel k) (b x t : ℝ) :
    reflected k b x t = reflected k b t x := by
  rw [reflected, reflected, scaled_symm hk b x t, scaled_symm hk b x (-t), scaled_neg_neg hk]

theorem reflected_row (hk : SymKernel k) (hb : 0 < b) (x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (reflected k b x t) ∂halfVol = 1 := by
  have h1 : Measurable fun t => ENNReal.ofReal (scaled k b x t) :=
    ((scaled_joint hk b).comp measurable_prodMk_left).ennreal_ofReal
  rw [← scaled_row hk hb x, ← fold_lintegral h1]
  refine lintegral_congr fun t => ?_
  exact ENNReal.ofReal_add (scaled_nonneg hk hb _ _) (scaled_nonneg hk hb _ _)

theorem reflected_memLp (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    MemLp (fun x => reflected k b x t) 2 halfVol :=
  ((scaled_memLp hk hb t).add (scaled_memLp hk hb (-t))).restrict _

theorem reflected_sq (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    ∫ x, reflected k b x t ^ 2 ∂halfVol ≤ (2 * ∫ u, k u ^ 2) / b := by
  have h1 := scaled_sq_int hk hb t
  rw [mul_div_assoc, ← scaled_sq k hb t, ← fold_integral h1, ← integral_const_mul]
  refine integral_mono (reflected_memLp hk hb t).integrable_sq
    ((h1.restrict.add h1.comp_neg.restrict).const_mul 2) fun x => ?_
  simp only [reflected, scaled_neg_neg hk]
  nlinarith [sq_nonneg (scaled k b x t - scaled k b x (-t))]

/-- The setting of the selection theorem on the half-line. -/
theorem half_setup (hk : SymKernel k) (h : HalfH1 f) : ∃ F, ∀ b, 0 < b →
    KerSetup halfVol (halfLaw f) (evenExt f) F 1 ((2 * ∫ u, k u ^ 2) / b) (reflected k b) :=
  ⟨_, fun b hb => KerSetup.of_schur (evenExt_pair h).continuous.measurable
    (fun x => h.nonneg _ (abs_nonneg x)) (fun x => (le_abs_self _).trans ((evenExt_pair h).bound x))
    ((evenExt_pair h).usq.restrict _) (halfLaw_even f) (reflected_joint hk b)
    (reflected_nonneg hk hb) (fun x => (reflected_row hk hb x).le)
    (fun t => by simp only [reflected_symm hk b _ t]; exact (reflected_row hk hb t).le)
    (reflected_memLp hk hb) (reflected_sq hk hb)⟩

/-- The mean of the reflected estimate is the mean on the line for the even extension. -/
theorem reflected_mean (hk : SymKernel k) (h : HalfH1 f) (hb : 0 < b) (x : ℝ) :
    ∫ t, reflected k b x t * evenExt f t ∂halfVol = ∫ t, scaled k b x t * evenExt f t := by
  have h1 : Integrable fun t => scaled k b x t * evenExt f t := by
    simp only [scaled_symm hk b x]
    exact (scaled_memLp hk hb x).integrable_mul (evenExt_pair h).usq
  rw [← fold_integral h1]
  simp only [reflected, evenExt_neg, add_mul]

/-- **(C) The pilot on the half-line.** For every density in H¹[0,∞) the reflected kernel estimate
with a width chosen by least-squares cross-validation on the same sample has risk o(n^{-2/3}). The
value f(0) may be positive. -/
theorem half_cv_pilot (hk : SymKernel k) (h : HalfH1 f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)}
    (hs : ∀ n, CvSelect halfVol (reflected k) n (s n)) :
    HalfPilotRisk f fun n => cvPilot (reflected k) n (s n) := by
  have := halfLaw_prob h
  obtain ⟨F, hF⟩ := half_setup hk h
  obtain ⟨ρ, h0, h1, h2⟩ := bias_small hk (evenExt_pair h)
  have hb (b : ℝ) (hb : 0 < b) :
      ∫ x, (cen (halfLaw f) (reflected k b) x - evenExt f x) ^ 2 ∂halfVol ≤ b ^ 2 * ρ b := by
    refine integral_le_of_lintegral ((((hF b hb).cen_meas.sub
      (evenExt_pair h).continuous.measurable).pow_const 2).aestronglyMeasurable)
      (fun _ => sq_nonneg _) (mul_nonneg (sq_nonneg b) (h0 b)) ?_
    simp only [cen, (hF b hb).integral_law, reflected_mean hk h hb]
    exact (setLIntegral_le_lintegral _ _).trans (h2 b hb)
  have h5 : 0 ≤ 2 * ∫ u, k u ^ 2 :=
    mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨h3, h4⟩ := cv_rate h5 hF h0 h1 hb hs
  have e (g : ℝ → ℝ) : ∫ x, (g x - evenExt f x) ^ 2 ∂halfVol = ∫ x in Ici 0, (g x - f x) ^ 2 :=
    integral_congr_ae ((evenExt_ae f).mono fun x hx => by simp only [hx])
  simp only [e] at h3 h4
  exact ⟨fun n X => linPilot_memLp (reflected_memLp hk (width_pos _)) X,
    (eventually_ge_atTop 2).mono h3, h4⟩

/-- One choice of the width, a function of the sample only, serves all densities in H¹[0,∞). -/
theorem half_cv_exists (hk : SymKernel k) :
    ∃ s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n), (∀ n, CvSelect halfVol (reflected k) n (s n)) ∧
      ∀ f : ℝ → ℝ, HalfH1 f → HalfPilotRisk f fun n => cvPilot (reflected k) n (s n) := by
  choose s hs using exists_cvSelect halfVol (K := reflected k) (reflected_joint hk)
  exact ⟨s, hs, fun f h => half_cv_pilot hk h hs⟩

end OracleCount.KernelCv
