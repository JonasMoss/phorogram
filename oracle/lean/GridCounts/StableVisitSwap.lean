module
public import GridCounts.StableVisitApart
import Mathlib.Tactic

/-! # Exchanging two vertical strips at a fixed site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Translate each of the two disjoint intervals onto the other and leave
their complement fixed. This involution preserves Lebesgue measure.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitSwap (d A B v : ℝ) : ℝ :=
  if |v-A| ≤ d then v+(B-A) else if |v-B| ≤ d then v+(A-B) else v

theorem visitSwap_abs (d A B v : ℝ) : |visitSwap d A B v-v| ≤ |B-A| := by
  unfold visitSwap
  split
  · rw [add_sub_cancel_left]
  split
  · rw [add_sub_cancel_left,abs_sub_comm]
  · rw [sub_self,abs_zero]
    exact abs_nonneg _

variable {d A B : ℝ}

theorem visitSwap_involutive (h : ∀ v, |v-A| ≤ d → ¬ |v-B| ≤ d) :
    Function.Involutive (visitSwap d A B) := by
  intro v
  by_cases ha : |v-A| ≤ d
  · have hb : |v+(B-A)-B| ≤ d := by rw [show v+(B-A)-B = v-A by ring]; exact ha
    have hn : ¬ |v+(B-A)-A| ≤ d := fun hp => h _ hp hb
    simp only [visitSwap,ha,hb,hn,ite_true,ite_false]
    ring
  by_cases hb : |v-B| ≤ d
  · have hp : |v+(A-B)-A| ≤ d := by rw [show v+(A-B)-A = v-B by ring]; exact hb
    simp only [visitSwap,ha,hb,hp,ite_true,ite_false]
    ring
  simp [visitSwap,ha,hb]

theorem visitSwap_preserving (h : ∀ v, |v-A| ≤ d → ¬ |v-B| ≤ d) :
    MeasurePreserving (visitSwap d A B) volume volume := by
  let S (a : ℝ) := {v : ℝ | |v-a| ≤ d}
  have hm (a : ℝ) : MeasurableSet (S a) :=
    measurableSet_le (measurable_id.sub measurable_const).abs measurable_const
  have hf : Measurable (visitSwap d A B) := by
    unfold visitSwap
    exact Measurable.ite (hm A) (measurable_id.add measurable_const)
      (Measurable.ite (hm B) (measurable_id.add measurable_const) measurable_id)
  have move (a b : ℝ) (ht : ∀ v ∈ S a, visitSwap d A B v = v+(b-a)) :
      Measure.map (visitSwap d A B) (volume.restrict (S a)) = volume.restrict (S b) := by
    have hp := (measurePreserving_add_right volume (b-a)).restrict_preimage (hm b)
    have he : (fun v => v+(b-a)) ⁻¹' S b = S a := by
      ext v
      change |v+(b-a)-b| ≤ d ↔ |v-a| ≤ d
      rw [show v+(b-a)-b = v-a by ring]
    rw [he] at hp
    exact (Measure.map_congr ((ae_restrict_mem (hm a)).mono ht)).trans hp.map_eq
  have ha := move A B (fun v hv => ite_eq_left hv)
  have hb := move B A (fun v hv => by
    have hn : ¬ |v-A| ≤ d := fun hp => h v hp hv
    simp [visitSwap,hn,show |v-B| ≤ d from hv])
  have hc : Measure.map (visitSwap d A B) (volume.restrict (S A ∪ S B)ᶜ) =
      volume.restrict (S A ∪ S B)ᶜ := by
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem ((hm A).union (hm B)).compl] with v hv
    change ¬ (|v-A| ≤ d ∨ |v-B| ≤ d) at hv
    simp [visitSwap,(not_or.mp hv).1,(not_or.mp hv).2]
  have hd : Disjoint (S A) (S B) := Set.disjoint_left.mpr fun {v} => h v
  have decomp : volume.restrict (S A) + volume.restrict (S B) +
      volume.restrict (S A ∪ S B)ᶜ = volume := by
    rw [← Measure.restrict_union hd (hm B),Measure.restrict_add_restrict_compl ((hm A).union (hm B))]
  refine ⟨hf,?_⟩
  rw [← decomp,Measure.map_add _ _ hf,Measure.map_add _ _ hf,ha,hb,hc,add_comm (volume.restrict (S B))]

end OracleCount.GridCone
