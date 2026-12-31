module
public import GridCounts.StableVisitSwapPi
import Mathlib.Tactic

/-! # Simultaneous exchange where the vertical strips are disjoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The centers may depend on heights outside S. Leave a coordinate alone
if the two closed intervals touch or overlap.
-/

open MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitExchange {k : ℕ} (S : Set (Fin k)) (d : ℝ) (A B : (Fin k → ℝ) → Fin k → ℝ)
    (v : Fin k → ℝ) (i : Fin k) :=
  if i ∈ S ∧ 2*d < |B v i - A v i| then visitSwap d (A v i) (B v i) (v i) else v i

private theorem visitExchange_sep {d a b : ℝ} (h : 2*d < |b-a|) :
    ∀ z, |z-a| ≤ d → ¬ |z-b| ≤ d := by
  intro z ha hb
  rw [abs_sub_comm] at hb
  linarith [abs_sub_le b z a]

variable {k : ℕ} {S : Set (Fin k)} {A B : (Fin k → ℝ) → Fin k → ℝ}

theorem visitExchange_preserving (d : ℝ) (ha : Measurable A) (hb : Measurable B)
    (hfix : ∀ v w, (∀ i ∉ S, v i = w i) → A v = A w ∧ B v = B w) :
    MeasurePreserving (visitExchange S d A B) volume volume := by
  let F (v : Fin k → ℝ) (i : Fin k) (z : ℝ) :=
    if i ∈ S ∧ 2*d < |B v i - A v i| then visitSwap d (A v i) (B v i) z else z
  refine visit_fiber_preserving S F ?_ ?_ ?_ ?_
  · intro i
    have hA : Measurable (fun p : (Fin k → ℝ) × ℝ => A p.1 i) :=
      (measurable_pi_apply i).comp (ha.comp measurable_fst)
    have hB : Measurable (fun p : (Fin k → ℝ) × ℝ => B p.1 i) :=
      (measurable_pi_apply i).comp (hb.comp measurable_fst)
    unfold F visitSwap
    by_cases hi : i ∈ S
    · simp only [hi,true_and]
      refine Measurable.ite (measurableSet_lt measurable_const (hB.sub hA).abs) ?_ measurable_snd
      exact Measurable.ite (measurableSet_le (measurable_snd.sub hA).abs measurable_const)
        (measurable_snd.add (hB.sub hA))
        (Measurable.ite (measurableSet_le (measurable_snd.sub hB).abs measurable_const)
          (measurable_snd.add (hA.sub hB)) measurable_snd)
    · simpa only [hi,false_and,ite_false] using (measurable_snd :
        Measurable (fun p : (Fin k → ℝ) × ℝ => p.2))
  · intro v i
    by_cases h : i ∈ S ∧ 2*d < |B v i - A v i|
    · simp only [F,ite_eq_left h]
      exact visitSwap_preserving (visitExchange_sep h.2)
    · simp only [F,h,ite_false]
      exact MeasurePreserving.id _
  · intro v w h
    obtain ⟨hA,hB⟩ := hfix v w h
    unfold F
    rw [hA,hB]
  · intro i hi v z
    simp [F,hi]

theorem visitExchange_involutive (d : ℝ)
    (hfix : ∀ v w, (∀ i ∉ S, v i = w i) → A v = A w ∧ B v = B w) :
    Function.Involutive (visitExchange S d A B) := by
  intro v
  obtain ⟨hA,hB⟩ := hfix (visitExchange S d A B v) v
    (fun i hi => by simp [visitExchange,hi])
  funext i
  by_cases h : i ∈ S ∧ 2*d < |B v i - A v i|
  · simp only [visitExchange,hA,hB,ite_eq_left h]
    exact visitSwap_involutive (visitExchange_sep h.2) _
  · simp only [visitExchange,hA,hB,h,ite_false]

end OracleCount.GridCone
