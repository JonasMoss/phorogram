module
public import GridCounts.StableRamp
public import GridCounts.JumpTieSlice
public import GridCounts.PriceUnitLaw
import Mathlib.Tactic

/-! # A ramp on the Gaussian grid

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Translate each increment by the part of the ramp it crosses. The sum
of the squared shifts divided by the mesh is at most the squared
slope times the length of the ramp, even when the cuts miss the grid.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u a b : ℝ}

def rampSteps (k : ℕ) (u a b h : ℝ) (i : Fin k) : ℝ :=
  h * (ramp a b (u*i.succ.val) - ramp a b (u*i.castSucc.val))

theorem rampSteps_cost (hu : 0 < u) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u*k) (h : ℝ) :
    ∑ i : Fin k, (rampSteps k u a b h i)^2 / (u.toNNReal:ℝ) ≤ h^2*(b-a) := by
  let g (i : Fin (k+1)) := ramp a b (u*i.val)
  have h₀ : g 0 = 0 := by simp [g,ramp,max_eq_left ha,min_eq_right hab]
  have hk : g (Fin.last k) = b-a := by
    simp only [g,Fin.val_last,ramp,min_eq_left (hb.trans (le_max_right _ _))]
  have hs := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  have ht : ∑ i : Fin k, (g i.succ - g i.castSucc) = b-a := by
    rw [Finset.sum_sub_distrib]
    linarith only [hs,h₀,hk]
  rw [← ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : u*i.succ.val = u*i.castSucc.val + u := by
    simp [mul_add]
  have hp : u*i.castSucc.val ≤ u*i.succ.val := by linarith only [he,hu]
  obtain ⟨hl,hr⟩ := ramp_step (a:=a) (b:=b) hp
  rw [rampSteps,mul_pow,Real.coe_toNNReal _ hu.le,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr ?_) (sq_nonneg _)
  unfold g
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hr.trans_eq (by linarith only [he])) hl

theorem gridPath_rampSteps (ha : 0 ≤ a) (hab : a ≤ b) (u h : ℝ) (v : Fin k → ℝ)
    (i : Fin (k+1)) :
    gridPath (v + rampSteps k u a b h) i = gridPath v i + h*ramp a b (u*i.val) := by
  unfold gridPath
  induction i using Fin.induction with
  | zero => simp [ramp,max_eq_left ha,min_eq_right hab]
  | succ i ih =>
    rw [Fin.partialSum_succ,Fin.partialSum_succ,ih,Pi.add_apply,rampSteps]
    ring

theorem rampSteps_integral (hu : 0 < u) (ha : 0 ≤ a) (hab : a ≤ b)
    {f : (ℝ → ℝ) → ℝ} (hf : Measurable f)
    (he : ∀ W V : ℝ → ℝ, ∀ c : ℝ,
      (∀ z ∈ latticeSites 0 u ∩ Icc 0 (u*k), V z = W z + c) → f V = f W)
    (h : ℝ) :
    (∫ p, f (rampTilt (linePath p) a b h) ∂lineLaw) =
      ∫ v, f (readGrid (1/u) (gridPath (v + rampSteps k u a b h)))
        ∂normalProduct 0 (fun _ : Fin k => u.toNNReal) := by
  have hl := lineSteps_law k 0 hu
  have hm : Measurable (fun v => f (readGrid (1/u) (gridPath (v + rampSteps k u a b h)))) := by
    apply hf.comp
    apply measurable_pi_iff.mpr
    intro z
    unfold readGrid
    fun_prop
  rw [← hl.map_eq,integral_map hl.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  symm
  refine he _ _ (-linePath p 0) ?_
  intro z hz
  obtain ⟨i,rfl⟩ := jump_site_index hu hz
  rw [jump_readGrid hu,gridPath_rampSteps ha hab,
    ← Function.comp_apply (f := gridPath) (g := lineSteps k 0 u),← lineGrid_eq,
    lineGrid,rampTilt,zero_add]
  ring

end OracleCount.GridCone
