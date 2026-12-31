module
public import GridCounts.GMomentGrid
public import GridCounts.GaussPath
public import GridCounts.CostData
import Mathlib.Tactic

/-! # Identifying the drifted grid increments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
In natural coordinates a linear adjustment c of the physical mass
contributes the constant T c to the centering density.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {k : ℕ} {l r T Λ x R : ℝ} {t : Fin (k+1) → Icc l r}

private theorem step_target_integral (ht : 0 < T) (q : ℝ → ℝ) (l y : ℝ) :
    (∫ u in (0:ℝ)..T*(y-l), stepTarget T l q u) = T^2 * ∫ z in l..y, q z := by
  have div (u : ℝ) : u/T = T⁻¹*u := (inv_mul_eq_div _ _).symm
  simp only [stepTarget,div]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul q (inv_ne_zero ht.ne') l,
    mul_zero,add_zero,inv_mul_cancel_left₀ ht.ne',add_sub_cancel,smul_eq_mul,inv_inv]
  ring

private theorem drift_at_knot (hf : H1Density f) (h : WindowGrid T Λ x R t)
    (Z : WindowPath l r) (s c : ℝ) (i : Fin (k+1)) :
    let u := T*((t i).val-l)
    readGrid Λ (driftPath f T x s t Z) u =
      stepMass T l (fun v => stepGaussian f T Z v + c*v) u -
        T^2 * (probClock f l + c*l) -
        ∫ z in (0:ℝ)..u, stepTarget T l (stepLine f x s) z + T*c := by
  have ht := h.time
  have hsub := Icc_subset_Icc h.left ((t i).property.2.trans h.right)
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  have hi := (hc.mono hsub).intervalIntegrable_of_Icc (μ := volume) (t i).property.1
  have hq : Continuous (stepLine f x s) := by unfold stepLine; fun_prop
  have hq' : Continuous (stepTarget T l (stepLine f x s)) := by unfold stepTarget; fun_prop
  have he : (∫ v in l..(t i).val, f v) = probClock f (t i).val - probClock f l := by
    rw [probClock,probClock,prim_sub hf.dens.cont]
    refine intervalIntegral.integral_congr fun z hz => (ext_eq (hsub ?_)).symm
    rwa [uIcc_of_le (t i).property.1] at hz
  dsimp only
  rw [show readGrid Λ (driftPath f T x s t Z) (T*((t i).val-l)) =
        driftPath f T x s t Z i by rw [h.coord,readGrid_knot h.mesh],
    driftPath,cellDrift,intervalIntegral.integral_sub hi (hq.intervalIntegrable _ _),he,
    stepMass,mul_div_cancel_left₀ _ ht.ne',add_sub_cancel,stepGaussian,
    dite_eq_left (t i).property,intervalIntegral.integral_add (hq'.intervalIntegrable _ _)
      intervalIntegrable_const,step_target_integral ht,intervalIntegral.integral_const,smul_eq_mul]
  simp only [Subtype.coe_eta]
  field_simp
  ring

theorem WindowGrid.centred (h : WindowGrid T Λ x R t) (hf : H1Density f)
    (Z : WindowPath l r) (s c : ℝ) :
    CentredOn (latticeSites 0 (1/Λ) ∩ Icc 0 (T*(r-l)))
      (stepMass T l (fun v => stepGaussian f T Z v + c*v))
      (fun z => stepTarget T l (stepLine f x s) z + T*c)
      (readGrid Λ (driftPath f T x s t Z)) := by
  intro a ha b hb _
  obtain ⟨i,rfl⟩ := h.surj ha.1 ha.2
  obtain ⟨j,rfl⟩ := h.surj hb.1 hb.2
  have hq : Continuous (fun z => stepTarget T l (stepLine f x s) z + T*c) := by
    unfold stepTarget stepLine
    fun_prop
  rw [← intervalIntegral.integral_interval_sub_left (a := 0) (hq.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _),drift_at_knot hf h Z s c j,drift_at_knot hf h Z s c i]
  ring

end OracleCount.GridCone
