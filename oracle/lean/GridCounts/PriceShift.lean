module
public import GridCounts.ConeGaussianModel
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # Translations of the Gaussian lattice

For oracle/notes/ratio-one-general.md §3, (3.2). Translation of the
grid and subtraction of a common height preserve every path comparison.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem BestPath.price_shift {a u price : ℝ} {Y : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
    (h : BestPath (latticeSites a u) (fee Y id price) x n) (b c : ℝ) :
    BestPath (latticeSites (a-b) u) (fee (fun z => Y (b+z)-c) id price) (fun i => x i-b) n := by
  have h' : BestPath (latticeSites (a-b) u)
      (fun s t => fee Y id price (b+s) (b+t)) (fun i => x i-b) n := by
    refine ⟨fun i hi => mem_lattice_shift.mpr (by simpa using h.mem i hi),
      fun i hi => sub_lt_sub_right (h.inc i hi) b,?_⟩
    intro y m h0 hm hmem hinc
    have hz := h.best (fun i => b+y i) m (by simp [h0]) (by simp [hm])
      (fun i hi => mem_lattice_shift.mp (hmem i hi))
      (fun i hi => by linarith [hinc i hi])
    simpa only [pathCost,add_sub_cancel] using hz
  apply h'.recost
  intro s _ t _ hst
  have hb : b+s < b+t := by linarith
  simp only [fee,energy,targetBias_id hb,targetBias_id hst,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]

end OracleCount.GridCone
