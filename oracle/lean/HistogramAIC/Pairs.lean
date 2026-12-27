module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Paired training and test blocks for the cube-root correction.
See oracle/notes/count-optimism.md. -/
open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC

variable {X : Type*}

/-- R x y scores on block y the fit learned from block x. -/
def paired (R : X → X → ℝ) (z : X × X) :=
  ((R z.1 z.2 - R z.1 z.1) + (R z.2 z.1 - R z.2 z.2)) / 2

/-- Any common reference contrast depending on the evaluation block
alone cancels pathwise, even if much larger than the signal. -/
theorem paired_center (R : X → X → ℝ) (g : X → ℝ) (z : X × X) :
    paired (fun x y => R x y - g y) z = paired R z := by
  unfold paired
  ring

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem paired_mean (R : X → X → ℝ)
    (hi : Integrable (fun z : X × X => R z.1 z.2) (μ.prod μ))
    (ht : Integrable (fun x => R x x) μ) :
    (∫ z, paired R z ∂μ.prod μ) = (∫ x, ∫ y, R x y ∂μ ∂μ) - ∫ x, R x x ∂μ := by
  let D := fun z : X × X => R z.1 z.2 - R z.1 z.1
  have hd : Integrable D (μ.prod μ) := hi.sub (ht.comp_fst μ)
  change (∫ z, (D z + D z.swap) / 2 ∂μ.prod μ) = _
  erw [integral_div,integral_add hd hd.swap,integral_prod_swap D]
  unfold D
  rw [integral_sub hi (ht.comp_fst μ),integral_fun_fst (fun x => R x x),probReal_univ,one_smul,
    integral_prod _ hi]
  ring

/-- Finite-sample squared error about the mean for independent replicas,
applicable to scaled pairs even when their block size varies with n. -/
theorem replicas_mse {m : ℕ} (hm : 0 < m) {Y : X → ℝ} (h : MemLp Y 2 μ) :
    (∫ x, ((∑ i : Fin m, Y (x i)) / m - ∫ y, Y y ∂μ)^2
      ∂Measure.pi (fun _ : Fin m => μ)) = variance Y μ / m := by
  let ρ := Measure.pi fun _ : Fin m => μ
  let Z := ∑ i, fun x : Fin m → X => Y (x i)
  have hi (i : Fin m) : MemLp (fun x : Fin m → X => Y (x i)) 2 ρ :=
    h.comp_measurePreserving (measurePreserving_eval _ i)
  have hz : MemLp Z 2 ρ := memLp_finsetSum' _ fun i _ => hi i
  have he : (∫ x, Z x ∂ρ) = m * ∫ x, Y x ∂μ := by
    unfold Z
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable (by norm_num)]
    have he (i : Fin m) : (∫ x, Y (x i) ∂ρ) = ∫ x, Y x ∂μ := by
      have hp := measurePreserving_eval (fun _ : Fin m => μ) i
      have hy := h.aestronglyMeasurable
      rw [← hp.map_eq] at hy
      exact (integral_map hp.measurable.aemeasurable hy).symm.trans (by rw [hp.map_eq])
    simp [he,nsmul_eq_mul]
  have hv := variance_sum_pi (μ := fun _ : Fin m => μ) (X := fun _ => Y) (fun _ => h)
  change variance Z ρ = _ at hv
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have heq (x : Fin m → X) : ((∑ i, Y (x i)) / m - ∫ y, Y y ∂μ)^2 =
      (Z x - ∫ y, Z y ∂ρ)^2 / (m:ℝ)^2 := by
    rw [he]
    simp only [Z,Finset.sum_apply]
    field_simp
  simp_rw [heq]
  rw [integral_div, ← variance_eq_integral hz.aemeasurable,hv]
  field_simp

end OracleCount.HistogramAIC
