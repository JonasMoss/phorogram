module
public import GridCounts.VisitCurveSample
public import CountClt.PoissonWindow
public import H1Counts.Charge
import Mathlib.Tactic

/-! # Transport to the reference linear law

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Move every
observation into cumulative mass time and invert the linear CDF.
The transformed sample has the reference law. Returning to jump
times recovers the original cumulative counts simultaneously on
the entire support, including ties at test points.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.CLT

variable {n : ℕ} {f : ℝ → ℝ} {m : ℝ}

def visitTransport (f : ℝ → ℝ) (z : Fin n → ℝ) := fun i => uncdf (visitClock f (z i))

private theorem support (f : ℝ → ℝ) : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

variable (f) [IsProbabilityMeasure (densLaw f)]

theorem visitClock_lawTime : visitClock f = lawTime (densLaw f) := by
  funext x
  rw [visitClock,lawTime,ProbabilityTheory.cdf_eq_real]
  apply measureReal_congr
  filter_upwards [support f] with u hu
  simp [hu.1]

theorem visitClock_law : (densLaw f).map (visitClock f) = uniformTime := by
  have : NullSingletonClass (densLaw f) := by unfold densLaw; infer_instance
  rw [visitClock_lawTime,map_lawTime]

theorem visitTransport_law (n : ℕ) :
    MeasurePreserving (visitTransport (n := n) f) (iidLaw (densLaw f) n) (iidLaw linearLaw n) := by
  have hm : Measurable (visitClock f) := by
    rw [visitClock_lawTime]
    exact (monotone_lawTime _).measurable
  have h := uncdf_meas.comp hm
  have he : (densLaw f).map (uncdf ∘ visitClock f) = linearLaw := by
    rw [← Measure.map_map uncdf_meas hm,visitClock_law,uniform_uncdf]
  refine ⟨Measurable.of_eval fun i => h.comp (measurable_pi_apply i),?_⟩
  have : IsProbabilityMeasure ((densLaw f).map (uncdf ∘ visitClock f)) := by
    rw [he]; infer_instance
  unfold iidLaw
  change (Measure.pi (fun _ : Fin n => densLaw f)).map
    (fun x i => (uncdf ∘ visitClock f) (x i)) = _
  rw [Measure.pi_map_pi (f := fun _ => uncdf ∘ visitClock f) (fun _ => h.aemeasurable),he]

variable {f}

theorem visitTransport_counts (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ u ∈ Icc (0:ℝ) 1, m ≤ f u) (n : ℕ) :
    ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ x ∈ Icc (0:ℝ) 1,
      countIn (Ioc 0 (visitClock f x)) (sampleTimes n (visitTransport f z)) =
        countIn (Ioc 0 x) (draw n z) := by
  have hs : ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ i, z i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densLaw f) i)
      |>.quasiMeasurePreserving.ae (support f)
  have hF := visitClock_strict hf hm hl
  filter_upwards [hs] with z hz x hx
  unfold sampleTimes visitTransport countIn draw
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hz i
  have hi' := Ioc_subset_Icc_self hi
  have h₀ : 0 < visitClock f (z i) := by
    simpa [visitClock] using hF (left_mem_Icc.mpr zero_le_one) hi' hi.1
  simp only [cdf_uncdf h₀.le,mem_Ioc,h₀,hi.1,hF.le_iff_le hi' hx]

end OracleCount.GridCone
