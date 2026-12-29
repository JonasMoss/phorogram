module
public import GridCounts.StablePackShift
import Mathlib.Tactic

/-! # Charging a rare knot by disjoint height shifts

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Translate the selected event into n disjoint subsets of a comparison
event. The bound only pays once for the Gaussian tail.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem stable_pack {k n : ℕ} {u D H d : ℝ} {i j : Fin k} {E F : Set (Fin k → ℝ)}
    (hu : 0 < u) (hD : 0 < D) (hH : 0 < H) (hn : 0 < n) (hij : i ≠ j)
    (he : MeasurableSet E) (_hf : MeasurableSet F) (hd : n*|d| ≤ D)
    (h : ∀ v ∈ E, ∀ a : ℕ, 0 < a → a ≤ n → v + stableShift i j (a*d) ∈ F \ E)
    (hsmall : 10*D*H + 20*D^2 ≤ u) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real E ≤
      exp 1 / n * (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real F + 32*u^2/H^4 := by
  let μ := normalProduct 0 (fun _ : Fin k => u.toNNReal)
  let A := {v : Fin k → ℝ | v ∈ E ∧ |v i| ≤ H ∧ |v j| ≤ H}
  have hcoord (t : Fin k) : Measurable (fun v : Fin k → ℝ => |v t|) := by fun_prop
  have hm : MeasurableSet A := he.inter ((measurableSet_le (hcoord i)
    measurable_const).inter (measurableSet_le (hcoord j) measurable_const))
  refine (stable_gaussian_cutoff E i j hu hH).trans (add_le_add ?_ (stable_two_tail hu hH))
  let B := fun a : Fin n => {v | v - stableShift i j ((a.val+1:ℕ)*d) ∈ A}
  have hB (a : Fin n) : MeasurableSet (B a) := hm.preimage (measurable_id.sub_const _)
  have hdis : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    refine stable_pack_disjoint ?_
    intro v hv a ha hle hv'
    exact (h v hv.1 a ha hle).2 hv'.1
  have hs : (⋃ a, B a) ⊆ F := by
    intro v hv
    obtain ⟨a,ha⟩ := mem_iUnion.mp hv
    have h' := (h _ ha.1 (a.val+1) (Nat.succ_pos _) a.isLt).1
    rwa [sub_add_cancel] at h'
  have hb (a : Fin n) : μ.real A ≤ exp 1 * μ.real (B a) := by
    refine stable_pack_mass hu hD hij hm (fun v hv => hv.2) ?_ hsmall
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt) (abs_nonneg d)).trans hd
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← measureReal_iUnion_fintype hdis hB] at htotal
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact htotal.trans (mul_le_mul_of_nonneg_left (measureReal_mono hs) (exp_pos _).le)

end OracleCount.GridCone
