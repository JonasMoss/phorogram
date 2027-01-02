module
public import GridCounts.LocalRecord
public import SharpRisk.MassVar
public import GeneralPilot.Basic
import Mathlib.Tactic

/-! # Reading the centred path from the window record

For oracle/notes/ratio-one-general.md, §4. The grid can be any
countable family of locations. Counts and the empirical CDF both
use the strict left convention, including at the ends of a window.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {ι : Type*} {l r t T : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- Cumulative centred counts in natural units. -/
def windowPath (P : Measure ℝ) (n : ℕ) (T l : ℝ) (w : LocalPoints) (t : ℝ) :=
  ((w ⟨Ico l t,measurableSet_Ico⟩ : ℝ) - n * P.real (Ico l t)) / T

def pathMiss (P : Measure ℝ) (n : ℕ) (T l : ℝ) (u : ι → ℝ) (ρ : ℝ) :
    Set (LocalPoints × (ι → ℝ)) :=
  {z | ∃ i, ρ < |windowPath P n T l z.1 (u i) - z.2 i|}

theorem measurableSet_pathMiss [Countable ι] (P : Measure ℝ) (n : ℕ) (T l : ℝ)
    (u : ι → ℝ) (ρ : ℝ) : MeasurableSet (pathMiss P n T l u ρ) := by
  unfold pathMiss windowPath
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)

theorem path_mass (hf : H1Density f) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (densLaw f).real (Ico l r) = prim (ext f) r - prim (ext f) l := by
  rw [← hf.law_ext,SharpRisk.densLaw_Ico hf.dens hl hlr hr]

theorem path_count (hn : 0 < n) (X : Fin n → ℝ) (ht : t ∈ Icc l r) :
    (localRecord (Ico l r) (draw n X) ⟨Ico l t,measurableSet_Ico⟩ : ℝ) =
      n * (leftCDF X t - leftCDF X l) := by
  rw [localRecord,inter_eq_self_of_subset_right (Ico_subset_Ico_right ht.2),
    ← sampleMass_eq X ht.1, sampleMass, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  simp only [countIn,draw,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X i ∈ Ico l t <;> simp [← mem_Ico,h]

theorem windowPath_eq (hf : H1Density f) (hn : 0 < n) (X : Fin n → ℝ)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ∈ Icc l r) (T : ℝ) :
    windowPath (densLaw f) n T l (localRecord (Ico l r) (draw n X)) t =
      ((n:ℝ) * (leftCDF X t - prim (ext f) t) -
        (n:ℝ) * (leftCDF X l - prim (ext f) l)) / T := by
  rw [windowPath,path_count hn X ht,path_mass hf hl ht.1 (ht.2.trans hr)]
  ring

end OracleCount.GridCone
