module
public import GeneralPilot.Basic
public import H1Counts.Local

/-! Rightmost quantiles preserve strict-left empirical counts pathwise, including
at the heights of flat pieces of a continuous distribution function. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot
variable {f : ℝ → ℝ} {n : ℕ} {u x : ℝ}

def sublevel (f : ℝ → ℝ) (u : ℝ) :=
  Icc (0:ℝ) 1 ∩ {x | prim (ext f) x ≤ max 0 u}

private theorem sublevel_nonempty (f : ℝ → ℝ) (u : ℝ) : (sublevel f u).Nonempty :=
  ⟨0,⟨le_rfl,zero_le_one⟩,prim_zero.trans_le (le_max_left _ _)⟩

def rightQuant (f : ℝ → ℝ) (u : ℝ) := sSup (sublevel f u)

private theorem rightQuant_mem (hf : H1Density f) (u : ℝ) : rightQuant f u ∈ sublevel f u :=
  (isCompact_Icc.inter_right (isClosed_le (prim_cont hf.dens.cont) continuous_const)).sSup_mem
    (sublevel_nonempty f u)

theorem rightQuant_mono (f : ℝ → ℝ) : Monotone (rightQuant f) := by
  intro a b hab
  exact csSup_le_csSup (show BddAbove (sublevel f b) from
    ⟨1,fun _ hx => hx.1.2⟩) (sublevel_nonempty f a) fun _ hx =>
      ⟨hx.1, hx.2.trans (max_le_max_left _ hab)⟩

theorem rightQuant_lt (hf : H1Density f) (hu : 0 ≤ u) (hx : x ∈ Icc (0:ℝ) 1) :
    rightQuant f u < x ↔ u < prim (ext f) x := by
  rw [← not_le, ← not_le (a := prim (ext f) x)]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact ((hf.dens.mono h).trans (rightQuant_mem hf u).2).trans_eq (max_eq_right hu)
  exact le_csSup (show BddAbove (sublevel f u) from ⟨1,fun _ hx => hx.1.2⟩)
    ⟨hx,h.trans (le_max_right _ _)⟩

theorem rightQuant_law (hf : H1Density f) :
    MeasurePreserving (rightQuant f) uniformTime (densLaw f) := by
  refine ⟨(rightQuant_mono f).measurable,?_⟩
  rw [← hf.law_ext, ← hf.dens.map, Measure.map_map (rightQuant_mono f).measurable
    (prim_cont hf.dens.cont).measurable]
  have hr : rightQuant f ∘ prim (ext f) =ᵐ[densLaw (ext f)] id := by
    have hmem : ∀ᵐ x ∂densLaw (ext f), x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    have hpos : ∀ᵐ x ∂densLaw (ext f), 0 < ext f x := by
      rw [densLaw, ae_withDensity_iff hf.dens.cont.measurable.ennreal_ofReal]
      exact Eventually.of_forall fun x hx => by simpa using hx
    filter_upwards [hmem,hpos] with x hx hp
    have hu : 0 ≤ prim (ext f) x := prim_zero.symm.trans_le (hf.dens.mono hx.1.le)
    refine le_antisymm ?_ (not_lt.mp fun h =>
      (lt_irrefl _ ((rightQuant_lt hf hu (Ioc_subset_Icc_self hx)).mp h)))
    apply le_of_not_gt; intro h
    exact (hf.dens.prim_lt h (Or.inl hp)).not_ge
      ((rightQuant_mem hf _).2.trans_eq (max_eq_right hu))
  rw [Measure.map_congr hr, Measure.map_id]

def quantSample (f : ℝ → ℝ) (U : Fin n → ℝ) : Fin n → ℝ := fun i => rightQuant f (U i)

theorem quantSample_law (hf : H1Density f) (n : ℕ) :
    MeasurePreserving (quantSample (n := n) f) (iidLaw uniformTime n) (sampleLaw f n) := by
  have hm := (rightQuant_law hf).measurable
  refine ⟨Measurable.of_eval fun i => hm.comp (measurable_pi_apply i), ?_⟩
  have := hf.prob
  unfold quantSample iidLaw
  rw [Measure.pi_map_pi (f := fun _ => rightQuant f) (fun _ => hm.aemeasurable),
    (rightQuant_law hf).map_eq]
  rfl

theorem quantSample_left (hf : H1Density f) {U : Fin n → ℝ}
    (hU : ∀ i, U i ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    leftCDF (quantSample f U) x = leftCDF U (prim (ext f) x) := by
  unfold leftCDF quantSample
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [rightQuant_lt hf (hU i).1 hx]

theorem uniformTime_mem (n : ℕ) : ∀ᵐ U ∂iidLaw uniformTime n, ∀ i, U i ∈ Icc (0:ℝ) 1 := by
  have hm : ∀ᵐ x ∂uniformTime, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => uniformTime) i).quasiMeasurePreserving.ae
      (hm.mono fun _ hx => Ioc_subset_Icc_self hx)

end OracleCount.HaarRisk
