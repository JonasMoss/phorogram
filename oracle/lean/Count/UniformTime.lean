module

public import Count.Histogram
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Independence.Basic

/-! The change to uniform time for the linear density, first for a single
observation and then for a fixed sample size. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

def linearLaw : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal (density x))

theorem hasDerivAt_cdf (x : ℝ) : HasDerivAt cdf (density x) x := by
  have h := ((hasDerivAt_id' x).add ((hasDerivAt_id' x).pow 2)).div_const 2
  convert h using 1
  · rfl
  unfold density
  norm_num
  ring

@[fun_prop] theorem continuous_cdf : Continuous cdf := by unfold cdf; fun_prop

theorem strictMonoOn_cdf : StrictMonoOn cdf (Icc (0:ℝ) 1) := by
  intro y hy z _ hyz
  unfold cdf
  nlinarith [hy.1]

theorem cdf_image_Ioc : cdf '' Ioc (0:ℝ) 1 = Ioc (0:ℝ) 1 := by
  rw [ContinuousOn.image_Ioc_of_strictMonoOn zero_le_one continuous_cdf.continuousOn strictMonoOn_cdf]
  norm_num [cdf]

theorem linearLaw_map_cdf : linearLaw.map cdf = volume.restrict (Ioc (0:ℝ) 1) := by
  ext s hs
  have ht := continuous_cdf.measurable hs
  rw [Measure.map_apply continuous_cdf.measurable hs, linearLaw, withDensity_apply _ ht,
    Measure.restrict_restrict ht, Measure.restrict_apply hs]
  have hm := strictMonoOn_cdf.monotoneOn.mono
    (show cdf ⁻¹' s ∩ Ioc 0 1 ⊆ Icc 0 1 from
      (inter_subset_right).trans Ioc_subset_Icc_self)
  rw [lintegral_deriv_eq_volume_image_of_monotoneOn (ht.inter measurableSet_Ioc)
    (fun x _ => (hasDerivAt_cdf x).hasDerivWithinAt) hm,
    image_preimage_inter, cdf_image_Ioc]

instance : IsProbabilityMeasure linearLaw where
  measure_univ := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) linearLaw_map_cdf
    simpa [Measure.map_apply continuous_cdf.measurable, Real.volume_Ioc] using h

theorem linearLaw_pi_map_cdf (n : ℕ) :
    (Measure.pi (fun _ : Fin n => linearLaw)).map (fun x i => cdf (x i)) =
      Measure.pi (fun _ : Fin n => volume.restrict (Ioc (0:ℝ) 1)) := by
  rw [Measure.pi_map_pi (f := fun _ => cdf) (fun _ => continuous_cdf.measurable.aemeasurable)]
  simp_rw [linearLaw_map_cdf]

instance : NullSingletonClass linearLaw where
  measure_singleton x := (withDensity_absolutelyContinuous _ _)
    (measure_singleton (μ := volume.restrict (Ioc (0:ℝ) 1)) x)

theorem linearLaw_pi_interior (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => linearLaw), ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  have h : ∀ᵐ x ∂linearLaw, x ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have h' : ∀ᵐ x ∂linearLaw, x ≠ 1 := by simp [ae_iff]
  have hi : ∀ᵐ x ∂linearLaw, x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [h,h'] with x hx hne
    exact ⟨hx.1, hx.2.lt_of_ne hne⟩
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => linearLaw) i).quasiMeasurePreserving.ae hi

/-- Ties have zero probability for a finite iid sample from a diffuse law. -/
theorem pi_ae_injective {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), Function.Injective x := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let X (i : Fin n) : (Fin n → ℝ) → ℝ := Function.eval i
  have hX (i : Fin n) : MeasurePreserving (X i) P μ :=
    measurePreserving_eval (fun _ : Fin n => μ) i
  have hI : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Filter.Eventually.of_forall fun x => by simp [ae_iff]
  suffices h : ∀ᵐ x ∂P, ∀ i j, x i = x j → i = j by
    filter_upwards [h] with x hx
    exact fun {i j} => hx i j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  have hmap := (hI.indepFun hij).map_prod_eq_prod_map_map
    (hX i).measurable.aemeasurable (hX j).measurable.aemeasurable
  rw [(hX i).map_eq, (hX j).map_eq] at hmap
  rw [← hmap] at hp
  filter_upwards [ae_of_ae_map ((hX i).measurable.prodMk (hX j).measurable).aemeasurable hp]
    with x hx
  exact fun h => (hx h).elim

end OracleCount
