module
public import HistogramAIC.LikelihoodLinear
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Density of the labelled sample in oracle/notes/likelihood-count.md,
"Concentration on the price mesh in Lean". -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot

def jointDensity {m : ℕ} (X : Fin m → ℝ) := ∏ i, density (X i)

def sampleCube (m : ℕ) : Set (Fin m → ℝ) := univ.pi fun _ => Ioc 0 1

theorem iid_density (m : ℕ) :
    iid m = (volume.restrict (sampleCube m)).withDensity
      (fun X => ENNReal.ofReal (jointDensity X)) := by
  rw [sampleCube,volume_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let ν := fun i => μ.restrict (s i)
  have hz (i) : ν i ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hi (i) : Integrable density (ν i) := by
    have h : Integrable density μ :=
      (show Continuous density by unfold density; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact h.restrict
  have hp (i) : 0 ≤ᵐ[ν i] density := by
    apply (hz i).ae_le
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
    change 0 ≤ density x
    unfold density
    linarith [hx.1]
  have hj : Integrable jointDensity (Measure.pi ν) :=
    Integrable.fin_nat_prod (f:=fun _ => density) hi
  have hn : 0 ≤ᵐ[Measure.pi ν] jointDensity := by
    have h : ∀ᵐ X ∂Measure.pi ν, ∀ i, 0 ≤ density (X i) :=
      ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval ν i).ae (hp i)
    exact h.mono fun X hX => Finset.prod_nonneg fun i _ => hX i
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hj hn]
  unfold jointDensity
  rw [integral_fintype_prod_eq_prod (fun _ : Fin m => density),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg_of_ae (hp i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [linearLaw,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal (hi i) (hp i)]

theorem iid_ac (m : ℕ) : iid m ≪ volume := by
  rw [iid_density]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

end OracleCount.HistogramAIC.LikelihoodPilot
