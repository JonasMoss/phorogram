module

public import StepCounts.Bound
public import Count.FixedSample
public import Count.TubePath

/-! Densities on [0,1] with a square integrable derivative, their law, and the
passage to uniform times. The density may vanish and need not be monotone.
Internally f is continuous on the line and g is its derivative almost everywhere. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

structure Dens (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  int : ∀ a b, IntervalIntegrable g volume a b
  sq : ∀ a b, IntervalIntegrable (fun x => g x ^ 2) volume a b
  ftc : ∀ a b, f b - f a = ∫ x in a..b, g x
  mass : (∫ x in (0:ℝ)..1, f x) = 1

/-- The distribution function. -/
def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

/-- The law on [0,1] with density f. -/
def densLaw (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x))

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l t r c x y : ℝ}

theorem prim_deriv (hf : Continuous f) (x : ℝ) : HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont (hf : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun x => (prim_deriv hf x).continuousAt

theorem prim_sub (hf : Continuous f) (x y : ℝ) : prim f y - prim f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem Dens.mono (h : Dens f g) : Monotone (prim f) := fun x y hxy => sub_nonneg.mp (by
  rw [prim_sub h.cont]; exact intervalIntegral.integral_nonneg_of_forall hxy h.nonneg)

theorem prim_zero : prim f 0 = 0 := by simp [prim]

theorem Dens.prim_one (h : Dens f g) : prim f 1 = 1 := h.mass

theorem Dens.image (h : Dens f g) : prim f '' Icc 0 1 = Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨prim_zero.symm.trans_le (h.mono hx.1), (h.mono hx.2).trans_eq h.prim_one⟩
  · have := intermediate_value_Icc zero_le_one (prim_cont h.cont).continuousOn
    rwa [prim_zero, h.prim_one] at this

/-- Mass of a set is the length of its image. -/
theorem Dens.volume_image (h : Dens f g) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = volume (prim f '' s) :=
  lintegral_deriv_eq_volume_image_of_monotoneOn hs
    (fun x _ => (prim_deriv h.cont x).hasDerivWithinAt) (h.mono.monotoneOn _)

theorem Dens.map (h : Dens f g) : (densLaw f).map (prim f) = uniformTime := by
  ext s hs
  have hm := (prim_cont h.cont).measurable
  have ht := hm hs
  rw [Measure.map_apply hm hs, densLaw, withDensity_apply _ ht,
    Measure.restrict_restrict ht, h.volume_image (ht.inter measurableSet_Ioc),
    image_preimage_inter, uniformTime, Measure.restrict_apply hs]
  apply le_antisymm
  · refine (measure_mono (inter_subset_inter_right s (image_mono Ioc_subset_Icc_self))).trans_eq ?_
    rw [h.image]
    exact measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl _ s)
      Ioc_ae_eq_Icc.symm)
  · apply measure_mono
    apply inter_subset_inter_right
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.image.symm.subset (Ioc_subset_Icc_self hy)
    exact ⟨x, ⟨hx.1.lt_of_ne fun e => by rw [← e, prim_zero] at hy; exact hy.1.false, hx.2⟩, rfl⟩

theorem Dens.prob (h : Dens f g) : IsProbabilityMeasure (densLaw f) where
  measure_univ := by
    have := congrArg (fun μ : Measure ℝ => μ univ) h.map
    simpa [Measure.map_apply (prim_cont h.cont).measurable] using this

/-- The sample in probability time. -/
def times (f : ℝ → ℝ) (X : Fin n → ℝ) : Batch := draw n (fun i => prim f (X i))

theorem Dens.measurable_times (h : Dens f g) (n : ℕ) : Measurable (times (n := n) f) :=
  (measurable_draw n).comp (Measurable.of_eval fun i =>
    (prim_cont h.cont).measurable.comp (measurable_pi_apply i))

theorem Dens.pi_map (h : Dens f g) (n : ℕ) :
    (iidLaw (densLaw f) n).map (fun X i => prim f (X i)) = iidLaw uniformTime n := by
  have := h.prob
  rw [iidLaw, Measure.pi_map_pi (f := fun _ => prim f)
    (fun _ => (prim_cont h.cont).measurable.aemeasurable)]
  simp_rw [h.map]; rfl

/-- Events in time transfer to a fixed sample. The constant does not depend on f. -/
theorem failure_transfer : ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ n : ℕ, 0 < n →
    ∀ E : Set Batch, MeasurableSet E →
      (iidLaw (densLaw f) n).real (times f ⁻¹' E) ≤ C * √n * (batchLaw n).real E := by
  obtain ⟨C, hC, h⟩ := iid_transfer uniformTime
  refine ⟨C, hC, fun {f g} hf n hn E hE => le_of_eq_of_le ?_ ((h n hn).1 E hE)⟩
  have hm : Measurable (fun (X : Fin n → ℝ) i => prim f (X i)) := Measurable.of_eval fun i =>
    (prim_cont hf.cont).measurable.comp (measurable_pi_apply i)
  rw [measureReal_def, measureReal_def, ← hf.pi_map n,
    Measure.map_apply hm (measurable_draw _ hE)]
  rfl

/-- Properties of almost every sample. -/
structure Reg (f : ℝ → ℝ) (X : Fin n → ℝ) : Prop where
  mem : ∀ i, X i ∈ Ioo (0:ℝ) 1
  tmem : ∀ i, prim f (X i) ∈ Ioo (0:ℝ) 1
  inj : Function.Injective (times f X).2

theorem Dens.reg (h : Dens f g) (n : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, Reg f X := by
  have := h.prob
  have hac : densLaw f ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have h1 : ∀ᵐ x ∂densLaw f, x ∈ Ioo (0:ℝ) 1 := by
    have h2 : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2, hac.ae_le (Measure.ae_ne volume 1)] with x hx hne
    exact ⟨hx.1, hx.2.lt_of_ne hne⟩
  have hm := (prim_cont h.cont).measurable
  have h2 : ∀ᵐ x ∂densLaw f, prim f x ∈ Ioo (0:ℝ) 1 := by
    have h3 : ∀ᵐ x ∂uniformTime, x ∈ Ioo (0:ℝ) 1 := by
      have h4 : ∀ᵐ x ∂uniformTime, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
      filter_upwards [h4, (ae_restrict_of_ae (Measure.ae_ne volume 1) :
        ∀ᵐ x ∂uniformTime, x ≠ 1)] with x hx hne
      exact ⟨hx.1, hx.2.lt_of_ne hne⟩
    rw [← h.map] at h3
    exact ae_of_ae_map hm.aemeasurable h3
  have h3 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ∈ Ioo (0:ℝ) 1 ∧ prim f (X i) ∈ Ioo (0:ℝ) 1 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae (h1.and h2)
  have hm' : Measurable (fun (X : Fin n → ℝ) i => prim f (X i)) := Measurable.of_eval fun i =>
    hm.comp (measurable_pi_apply i)
  have h4 : ∀ᵐ X ∂iidLaw (densLaw f) n, Function.Injective (fun i => prim f (X i)) := by
    have h5 := pi_ae_injective (μ := uniformTime) n
    change ∀ᵐ x ∂iidLaw uniformTime n, _ at h5
    rw [← h.pi_map n] at h5
    exact ae_of_ae_map hm'.aemeasurable h5
  filter_upwards [h3, h4] with X h5 h6
  exact ⟨fun i => (h5 i).1, fun i => (h5 i).2, h6⟩

/-! ### Loss of one bin -/

/-- Mass error of the bin. -/
def massErr (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ := sampleMass X l r - (prim f r - prim f l)

private theorem sq_int (hf : Continuous f) (l r h : ℝ) :
    (∫ x in l..r, (f x - h)^2) =
      (∫ x in l..r, f x ^ 2) - 2*h*(prim f r - prim f l) + (r-l)*h^2 := by
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => 2*h*f x) volume l r :=
    (hf.const_mul _).intervalIntegrable _ _
  rw [prim_sub hf, ← intervalIntegral.integral_const_mul, ← smul_eq_mul (r-l),
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
  congr 1; ext x; ring

theorem loss_centered (hf : Continuous f) (hlr : l < r) (c : ℝ) :
    binLossOf f X l r = (∫ x in l..r, (f x - c)^2) + massErr f X l r ^ 2 / (r-l) -
      (prim f r - prim f l - c*(r-l))^2/(r-l) := by
  have := (sub_pos.mpr hlr).ne'
  rw [binLossOf, sq_int hf, sq_int hf, sampleHeight, massErr]
  field_simp
  ring

/-- The cost of a bin is at most a squared bias plus a squared mass error. -/
theorem Dens.loss_le (h : Dens f g) (hlr : l < r) :
    binLossOf f X l r ≤ (r-l)^2 * (∫ x in l..r, g x ^ 2) + massErr f X l r ^ 2 / (r-l) := by
  have hw := sub_pos.mpr hlr
  have h1 : (∫ x in l..r, (f x - f l)^2) ≤ ∫ _ in l..r, (r-l) * ∫ x in l..r, g x ^ 2 := by
    apply intervalIntegral.integral_mono_on hlr.le
      (((h.cont.sub continuous_const).pow 2).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    change (f x - f l)^2 ≤ _
    rcases hx.1.eq_or_lt with rfl | hlt
    · rw [sub_self]
      have := intervalIntegral.integral_nonneg_of_forall (μ := volume) hlr.le (fun x => sq_nonneg (g x))
      rw [zero_pow two_ne_zero]; exact mul_nonneg hw.le this
    rw [h.ftc]
    refine (integral_cauchy hlt (h.int _ _) (h.sq _ _)).trans ?_
    have h2 : (∫ x in l..x, g x ^ 2) ≤ ∫ x in l..r, g x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h.sq _ _)
    exact mul_le_mul (by linarith [hx.2]) h2
      (intervalIntegral.integral_nonneg_of_forall hx.1 fun _ => sq_nonneg _) hw.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [loss_centered h.cont hlr (f l)]
  have : 0 ≤ (prim f r - prim f l - f l*(r-l))^2/(r-l) := by positivity
  nlinarith

theorem loss_ge (hf : Continuous f) (hlr : l < r) :
    massErr f X l r ^ 2 / (r-l) ≤ binLossOf f X l r := by
  have hw := sub_pos.mpr hlr
  rw [div_le_iff₀ hw, mul_comm]
  have h1 := integral_cauchy hlr (g := fun x => f x - sampleHeight X l r)
    ((hf.sub continuous_const).intervalIntegrable _ _)
    (((hf.sub continuous_const).pow 2).intervalIntegrable _ _)
  refine le_of_eq_of_le ?_ h1
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul, sampleHeight, massErr]
  field_simp; ring

/-- Deviation of F from its chord. -/
def chordDev (f : ℝ → ℝ) (l t r : ℝ) : ℝ :=
  prim f l + (t-l)*((prim f r - prim f l)/(r-l)) - prim f t

/-- Exact gain of a split. -/
theorem bin_gain (hf : Continuous f) (hlt : l < t) (htr : t < r) :
    binLossOf f X l r - binLossOf f X l t - binLossOf f X t r =
      (r-l) * ((fittedCDF X l r t - leftCDF X t) *
        (2*chordDev f l t r - (fittedCDF X l r t - leftCDF X t))) / ((t-l)*(r-t)) := by
  have h1 := (sub_pos.mpr hlt).ne'
  have h2 := (sub_pos.mpr htr).ne'
  have h3 := (sub_pos.mpr (hlt.trans htr)).ne'
  have h4 : (∫ x in l..t, f x ^ 2) + (∫ x in t..r, f x ^ 2) = ∫ x in l..r, f x ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
    ((hf.pow 2).intervalIntegrable l t) ((hf.pow 2).intervalIntegrable t r)
  simp only [binLossOf, sq_int hf, ← h4, sampleHeight, fittedCDF, chordDev,
    sampleMass_eq X hlt.le, sampleMass_eq X htr.le, sampleMass_eq X (hlt.trans htr).le]
  field_simp
  ring

theorem PartitionOn.histLoss_cont {allowed : ℝ → Prop} {B : Bins} (h : PartitionOn allowed B)
    (X : Fin n → ℝ) (hf : Continuous f) : histLoss f X B = lossOf f X B := by
  rw [histLoss, (h.integrate X (fun c z => (c - f z) ^ 2) (by intro c; fun_prop)).2]
  unfold lossOf binLossOf
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [fun z => sub_sq_comm (f z) (sampleHeight X e.1 e.2)]

end OracleCount
