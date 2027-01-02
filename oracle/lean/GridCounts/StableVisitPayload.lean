module
public import GridCounts.StableVisitSwap
import Mathlib.Tactic

/-! # Relative heights in a pair of exchanged strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Record the signed offset inside a strip and no value outside it.
Translating the strips interchanges these records exactly.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitPayload (d a v : ℝ) : Option ℝ := if |v-a| ≤ d then some (v-a) else none

theorem visitPayload_swap {d a b : ℝ} (hg : 2*d < |b-a|) (v : ℝ) :
    visitPayload d a (visitSwap d a b v) = visitPayload d b v ∧
    visitPayload d b (visitSwap d a b v) = visitPayload d a v := by
  have sep (z : ℝ) (ha : |z-a| ≤ d) : ¬ |z-b| ≤ d := by
    intro hb
    rw [abs_sub_comm] at hb
    linarith [abs_sub_le b z a]
  by_cases ha : |v-a| ≤ d
  · have he : v+(b-a)-b = v-a := by ring
    have hn : ¬ |v+(b-a)-a| ≤ d := fun hp => sep _ hp (by rwa [he])
    simp [visitSwap,visitPayload,ha,sep v ha,hn,he]
  by_cases hb : |v-b| ≤ d
  · have he : v+(a-b)-a = v-b := by ring
    have hn := sep (v+(a-b)) (by rwa [he])
    simp [visitSwap,visitPayload,ha,hb,hn,he]
  simp [visitSwap,visitPayload,ha,hb]

theorem visitPayload_recover {d a b v w : ℝ} (he : visitPayload d a v = visitPayload d b w)
    (hv : |v-a| ≤ d) : v-a = w-b ∧ |w-b| ≤ d := by
  by_cases hw : |w-b| ≤ d
  · exact ⟨by simpa [visitPayload,hv,hw] using he,hw⟩
  · simp [visitPayload,hv,hw] at he

end OracleCount.GridCone
