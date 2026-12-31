module
public import GridCounts.CostClose
public import GridCounts.CostScale
public import GridCounts.PathStrong
import Mathlib.Tactic

/-! # The window approximation on the original sample

For oracle/notes/ratio-one-general.md, §5, step 1, (5.1). Retain the
whole sample when drawing the path from the conditional kernel. The
window error then controls the cumulative masses in natural units up
to the vertical shift of the empirical process at the left endpoint.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

def stepGaussian (f : ℝ → ℝ) (T : ℝ) {l r : ℝ} (Z : WindowPath l r) (t : ℝ) :=
  probClock f t + (if ht : t ∈ Icc l r then Z ⟨t,ht⟩ else 0) / T^2

def stepData (f : ℝ → ℝ) (n : ℕ) {l r : ℝ} (J : Measure (LocalPoints × WindowPath l r))
    [IsProbabilityMeasure J] : Measure ((Fin n → ℝ) × WindowPath l r) :=
  iidLaw (densLaw f) n ⊗ₘ J.condKernel.comap (fun X => localRecord (Ico l r) (draw n X))
    ((measurable_localRecord measurableSet_Ico).comp (measurable_draw n))

variable {f : ℝ → ℝ} {n : ℕ} {l r C δ ε : ℝ} {J : Measure (LocalPoints × WindowPath l r)}
  [IsProbabilityMeasure J]

instance stepData_prob (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J] :
    IsProbabilityMeasure (stepData f n J) := by
  unfold stepData
  infer_instance

theorem stepData_fst (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J] :
    (stepData f n J).fst = iidLaw (densLaw f) n :=
  Measure.fst_compProd _ _

theorem stepData_record (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J] :
    (stepData f n J).map (Prod.map (fun X => localRecord (Ico l r) (draw n X)) id) =
      ((iidLaw (densLaw f) n).map (fun X => localRecord (Ico l r) (draw n X))) ⊗ₘ J.condKernel := by
  have hm : Measurable (fun X => localRecord (Ico l r) (draw n X)) :=
    (measurable_localRecord measurableSet_Ico).comp (measurable_draw n)
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw (densLaw f) n) hm.aemeasurable).mpr
    inferInstance
  ext E he
  have h := hm.prodMap (measurable_id (α := WindowPath l r))
  rw [stepData,Measure.map_apply h he,Measure.compProd_apply (he.preimage h),
    Measure.compProd_apply he,lintegral_map (Kernel.measurable_kernel_prodMk_left he) hm]
  rfl

private theorem stepData_close {X : Fin n → ℝ} {Z : WindowPath l r} {T ρ : ℝ}
    (hf : H1Density f) (hn : 0 < n) (hl : 0 ≤ l) (hr : r ≤ 1)
    (ht : 0 < T) (hc : T^3 = (n:ℝ))
    (he : ∀ t : Icc l r,
      |windowPath (densLaw f) n T l (localRecord (Ico l r) (draw n X)) t.val - Z t| ≤ ρ) :
    MassClose 0 (T*(r-l)) ρ (stepMass T l (leftCDF X)) (stepMass T l (stepGaussian f T Z)) := by
  refine MassClose.symm ⟨T^2*(leftCDF X l - probClock f l),fun z hz => ?_⟩
  have hw : l+z/T ∈ Icc l r :=
    ⟨le_add_of_nonneg_right (div_nonneg hz.1 ht.le),by
      linarith only [(div_le_iff₀ ht).mpr (show z ≤ (r-l)*T by rw [mul_comm]; exact hz.2)]⟩
  have h := he ⟨l+z/T,hw⟩
  rw [windowPath_eq hf hn X hl hr hw,← hc] at h
  rw [stepMass,stepMass,stepGaussian,dite_eq_left hw]
  unfold probClock
  refine le_trans (le_of_eq ?_) h
  congr 1
  field_simp
  ring

theorem StrongWindow.data_close (h : StrongWindow f n l r C δ ε J)
    (hf : H1Density f) (hn : 0 < n) (hl : 0 ≤ l) (hr : r ≤ 1) :
    ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ ε ∧
      ∀ z : (Fin n → ℝ) × WindowPath l r, z ∉ E →
        MassClose 0 (cubeTime n*(r-l)) (C*log (n:ℝ)/cubeTime n)
          (stepMass (cubeTime n) l (leftCDF z.1))
          (stepMass (cubeTime n) l (stepGaussian f (cubeTime n) z.2)) := by
  have := hf.prob
  obtain ⟨E,⟨he,hE⟩,_,hp⟩ := h.bound
  let F := Prod.map (fun X => localRecord (Ico l r) (draw n X)) (id : WindowPath l r → _)
  have hm : Measurable F :=
    ((measurable_localRecord measurableSet_Ico).comp (measurable_draw n)).prodMap measurable_id
  refine ⟨F ⁻¹' E,he.preimage hm,?_,?_⟩
  · rw [← map_measureReal_apply hm he]
    rwa [← stepData_record f n J] at hp
  · intro z hz
    apply stepData_close hf hn hl hr (by unfold cubeTime; positivity) (cubeTime_cube n)
    exact fun t => le_of_not_gt fun ht => hz ((hE (draw n z.1) z.2).mpr ⟨t,ht⟩)

end OracleCount.GridCone
