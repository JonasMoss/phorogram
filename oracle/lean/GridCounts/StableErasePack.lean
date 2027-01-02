module
public import GridCounts.StablePack
import Mathlib.Tactic

/-! # Packing the shifts that change the optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep only shifts into a target event F. Each shift can act on
a different subset of E, since disjointness holds on the whole
of E. The resulting estimate counts the successful shifts.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


theorem stable_pack_sum {k n : ℕ} {u D H d : ℝ} {i j : Fin k} {E F : Set (Fin k → ℝ)}
    (hu : 0 < u) (hD : 0 < D) (hH : 0 < H) (hij : i ≠ j)
    (he : MeasurableSet E) (hf : MeasurableSet F) (hd : n*|d| ≤ D)
    (h : ∀ v ∈ E, ∀ a : ℕ, 0 < a → a ≤ n → v + stableShift i j (a*d) ∉ E)
    (hsmall : 10*D*H + 20*D^2 ≤ u) :
    let μ := normalProduct 0 (fun _ : Fin k => u.toNNReal)
    ∑ a : Fin n, μ.real {v | v ∈ E ∧ v + stableShift i j ((a.val+1:ℕ)*d) ∈ F} ≤
      exp 1 * μ.real F + n*(32*u^2/H^4) := by
  intro μ
  let T (a : Fin n) := stableShift i j ((a.val+1:ℕ)*d)
  let P (a : Fin n) := {v | v ∈ E ∧ v + T a ∈ F}
  let A (a : Fin n) := {v | v ∈ P a ∧ |v i| ≤ H ∧ |v j| ≤ H}
  let B (a : Fin n) := {v | v - T a ∈ A a}
  have hcoord (t : Fin k) : Measurable (fun v : Fin k → ℝ => |v t|) := by fun_prop
  have hm (a) : MeasurableSet (A a) := (he.inter (hf.preimage
    (measurable_id.add_const (T a)))).inter ((measurableSet_le (hcoord i)
      measurable_const).inter (measurableSet_le (hcoord j) measurable_const))
  have hB (a) : MeasurableSet (B a) := (hm a).preimage (measurable_id.sub_const _)
  have hdis : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hab
    exact (stable_pack_disjoint h hab).mono (fun _ hv => hv.1.1) (fun _ hv => hv.1.1)
  have hs : (⋃ a, B a) ⊆ F := by
    intro v hv
    obtain ⟨a,ha⟩ := mem_iUnion.mp hv
    have h' : v - T a + T a ∈ F := ha.1.2
    rwa [sub_add_cancel] at h'
  have hb (a) : μ.real (P a) ≤ exp 1 * μ.real (B a) + 32*u^2/H^4 := by
    refine (stable_gaussian_cutoff (P a) i j hu hH).trans
      (add_le_add ?_ (stable_two_tail hu hH))
    refine stable_pack_mass hu hD hij (hm a) (fun _ hv => hv.2) ?_ hsmall
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt) (abs_nonneg d)).trans hd
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← measureReal_iUnion_fintype hdis hB] at htotal
  exact htotal.trans (add_le_add (mul_le_mul_of_nonneg_left (measureReal_mono hs)
    (exp_pos _).le) le_rfl)

end OracleCount.GridCone
