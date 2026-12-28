module
public import GridCounts.Cone
public import PseudoRegular.BrownianWindow

/-!
# Near ties on a Brownian window sampled at a regular mesh

For the Gaussian side of Lemma 1 in oracle/notes/ratio-one-general.md,
§3. Normalize the window by Brownian scaling and put its increments
in units of one standard step before applying the discrete cone bound.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

variable {N M i : ℕ}

/-- Mesh points on [0,1], held at the right endpoint beyond N. -/
def meshPoint (N i : ℕ) : unitInterval :=
  ⟨if i ≤ N then (i:ℝ)/N else 1, by
    split
    · rename_i hi
      refine ⟨by positivity, ?_⟩
      by_cases hn : N = 0
      · simp [hn]
      exact (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hi)
    · exact ⟨zero_le_one, le_rfl⟩⟩

theorem meshPoint_val (hi : i ≤ N) : (meshPoint N i).val = (i:ℝ)/N := by
  simp [meshPoint, hi]

/-- A near tie on the mesh at the minimum in the middle half of the window. -/
def unitBad (N M : ℕ) (l : ℝ) : Set C(unitInterval,ℝ) :=
  badTip (fun i f => f (meshPoint N i)) N M (l/N)

theorem unitBad_meas (N M : ℕ) (l : ℝ) : MeasurableSet (unitBad N M l) :=
  badTip_meas (fun _ _ => ContinuousMap.measurable_eval _)

end OracleCount.GridCone
