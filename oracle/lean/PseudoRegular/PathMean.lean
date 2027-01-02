module

public import PseudoRegular.PathLimit
public import PseudoRegular.PathLaw
public import PseudoRegular.RunScale
import Mathlib.Tactic

/-! Mean convergence on factorial grids using one common Brownian path. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

variable {Ω : Type*} [MeasurableSpace Ω]

def pathMean (P : Measure Ω) (W : Ω → ℝ → ℝ) (s a b H : ℝ) :=
  ∫ ω, pathValue s a b H (W ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → ℝ} {s a b H : ℝ}

theorem pathGrid_one (s a b H : ℝ) (w : ℝ → ℝ) :
    pathGrid s a b H 1 w = pathCost a b H w (0,1) + s := by
  let c (i j : ℕ) := pathCost a b H w ((i:ℝ)/(1:ℕ),(j:ℝ)/(1:ℕ))
  obtain ⟨i,hi,he⟩ := opt_eq (fun i j => runEdge c i j + s) (j := 1) one_pos
  have hi' : i = 0 := by omega
  subst i
  obtain ⟨u,q,hu,hq,heq,hed⟩ := runEdge_eq c (i := 0) (j := 1) one_pos
  have hu' := Nat.le_mul_of_pos_left u hq
  have hq' := Nat.le_mul_of_pos_right q hu
  have hu1 : u = 1 := by omega
  have hq1 : q = 1 := by omega
  unfold pathGrid
  rw [he,opt_zero,zero_add,hed,hu1,hq1]
  simp [stretch,c]

theorem pathValue_integrable (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) :
    Integrable (fun ω => pathValue s a b H (W ω)) P := by
  apply (pathGrid_law hw s a b H one_pos).1.mono'
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ => (pathGrid_law hw s a b H (Nat.factorial_pos (n+1))).1.aestronglyMeasurable) ?_
    exact hc.mono fun _ h => pathGrid_tendsto hs hb hH h
  · exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pathValue_nonneg hs hb hH _)]
      exact pathValue_le_grid hs hb hH one_pos _

theorem runRisk_factorial_tendsto (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) :
    Tendsto (fun n : ℕ => runRisk s a b (H/(n+1).factorial) (n+1).factorial)
      atTop (𝓝 (pathMean P W s a b H)) := by
  have law (n : ℕ) := pathGrid_law hw s a b H (Nat.factorial_pos (n+1))
  unfold pathMean
  simp_rw [← fun n => (law n).2]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (law n).1.aestronglyMeasurable) (pathGrid_law hw s a b H one_pos).1 ?_ ?_
  · intro n
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pathGrid_nonneg hs hb hH (Nat.factorial_pos _) _),pathGrid_one]
      exact pathGrid_le_one _ _ _ _ (Nat.factorial_pos _) _
  · exact hc.mono fun _ h => pathGrid_tendsto hs hb hH h

theorem pathMean_le_runRisk (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) {m : ℕ} (hm : 0 < m) :
    pathMean P W s a b H ≤ runRisk s a b (H/m) m := by
  obtain ⟨hi,he⟩ := pathGrid_law hw s a b H hm
  exact (integral_mono (pathValue_integrable hw hc hs hb hH) hi
    (fun ω => pathValue_le_grid hs hb hH hm (W ω))).trans_eq he

end OracleCount.PseudoRegular
