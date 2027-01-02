module
public import GridCounts.JumpBlockSteps
public import Mathlib.Probability.IdentDistrib
import GridCounts.PriceScalePath
import Mathlib.Tactic

/-! # Independence and common law of Gaussian block counts

For oracle/notes/ratio-one-general.md §1, hypothesis (J). The count
is the same measurable function of the increments in each block.
A constant change of height cancels in the fee of every edge.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {k : ℕ} {u : ℝ}

private def countSteps (k : ℕ) (u β : ℝ) (z : Fin k → ℝ) : ℝ :=
  leastBins (latticeSites 0 u) (fee (readGrid (1/u) (gridPath z)) id (linePrice u β)) 0 (u*k)

private theorem measurable_countSteps (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    Measurable (countSteps k u β) := by
  refine (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_leastBins (F := fun z : Fin k → ℝ =>
      fee (readGrid (1/u) (gridPath z)) id (linePrice u β)) ?_ (countable_range _)
      ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (sampleSites_finite _ _ _ hu))
  intro a b
  have hm := measurable_gridPath (k := k)
  unfold fee energy readGrid
  fun_prop

private theorem countSteps_eq (hu : 0 < u) (a β : ℝ) (p : Path × Path)
    (W : ℝ → ℝ) (c : ℝ) (hW : ∀ i : Fin (k+1), W (u*i.val) = lineGrid k a u p i + c) :
    countSteps k u β (lineSteps k a u p) =
      (leastBins (latticeSites 0 u) (fee W id (linePrice u β)) 0 (u*k):ℝ) := by
  have h {t} (ht : t ∈ latticeSites 0 u ∩ Icc 0 (u*k)) :
      W t = readGrid (1/u) (lineGrid k a u p) t + c := by
    have hi : t ∈ latticeSites 0 (1/(1/u)) ∩ Icc 0 ((k:ℝ)/(1/u)) := by
      simpa [mul_comm] using ht
    obtain ⟨i,rfl⟩ := unit_site_idx (one_div_pos.mpr hu) hi.1 hi.2
    rw [readGrid_knot (one_div_pos.mpr hu),← hW,one_div,div_inv_eq_mul,mul_comm]
  unfold countSteps
  rw [← Function.comp_apply (f := gridPath) (g := lineSteps k a u),← lineGrid_eq]
  apply congrArg Nat.cast
  refine leastBins_dilation one_pos one_pos (one_mul _) (fun _ => by simp) ?_
  intro x hx y hy _
  rw [one_mul,one_mul,one_mul,fee,fee,energy,energy,h hx,h hy,add_sub_add_right_eq_sub]

private theorem jumpBlock_eq (hu : 0 < u) (k i : ℕ) (β : ℝ) :
    jumpBlock k i u β = countSteps k u β ∘ lineSteps k (u*((i:ℝ)*k)) u := by
  funext p
  exact (countSteps_eq hu _ _ p _ 0 (fun _ => (add_zero _).symm)).symm

theorem jumpBlock_law (hk : 0 < k) (hu : 0 < u) (i : ℕ) (β : ℝ) :
    IdentDistrib (jumpBlock k i u β) (fun p => (lineBins k u β p:ℝ)) lineLaw lineLaw := by
  have he : (fun p => (lineBins k u β p:ℝ)) = countSteps k u β ∘ lineSteps k 0 u := by
    funext p
    exact (countSteps_eq hu 0 β p (linePath p) (linePath p 0)
      (fun j => by simp [lineGrid])).symm
  rw [jumpBlock_eq hu,he]
  have hi := lineSteps_law k (u*((i:ℝ)*k)) hu
  have hj := lineSteps_law k 0 hu
  exact (IdentDistrib.mk hi.measurable.aemeasurable hj.measurable.aemeasurable
    (hi.map_eq.trans hj.map_eq.symm)).comp (measurable_countSteps hk hu β)

theorem jumpBlock_indep (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    iIndepFun (fun i => jumpBlock k i u β) lineLaw := by
  simp_rw [jumpBlock_eq hu]
  exact (lineSteps_indep hk hu).comp (fun _ => countSteps k u β)
    (fun _ => measurable_countSteps hk hu β)

end OracleCount.GridCone
