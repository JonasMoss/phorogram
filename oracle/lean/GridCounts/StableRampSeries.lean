module
public import GridCounts.StableRamp
import Mathlib.Tactic

/-! # One exceptional set for all partial sums

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use integrable upper bounds at each level, so no measurability is
required of the quantities being counted. The exceptional events for
the partial sums increase after adding a single null set.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

theorem ramp_series (F : ℕ → Path × Path → ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hv : ∀ n : ℕ, ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
      (∫ p, V p ∂lineLaw) ≤ B/2^n ∧ ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ F n p ≤ V p) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ N : ℕ,
      (∑ n ∈ range N, F n p) ≤ 2*B/q := by
  choose V hi hm ha using hv
  let Z := {p | ¬ ∀ n, 0 ≤ V n p ∧ F n p ≤ V n p}
  have hz : lineLaw.real Z = 0 := by
    have hz' : lineLaw Z = 0 := ae_iff.mp (ae_all_iff.mpr ha)
    rw [measureReal_def,hz',ENNReal.toReal_zero]
  let S (N : ℕ) (p : Path × Path) := ∑ n ∈ range N, V n p
  let E (N : ℕ) := {p | 2*B/q ≤ S N p} ∪ Z
  have hmono : Monotone E := by
    intro N M h p hp
    by_cases hz' : p ∈ Z
    · exact Or.inr hz'
    have hV : ∀ n, 0 ≤ V n p ∧ F n p ≤ V n p := not_not.mp hz'
    exact Or.inl ((show 2*B/q ≤ S N p from hp.resolve_right hz').trans
      (sum_le_sum_of_subset_of_nonneg (range_mono h) fun n _ _ => (hV n).1))
  have ht (N : ℕ) : lineLaw.real (E N) ≤ q := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hz,add_zero]
    have hp : ∀ᵐ p ∂lineLaw, 0 ≤ S N p := by
      filter_upwards [ae_all_iff.mpr ha] with p hp
      exact sum_nonneg fun n _ => (hp n).1
    apply le_of_mul_le_mul_left _ (show 0 < 2*B/q by positivity)
    refine (mul_meas_ge_le_integral_of_nonneg hp
      (integrable_finsetSum _ (fun n _ => hi n)) _).trans ?_
    unfold S
    rw [integral_finsetSum _ (fun n _ => hi n),div_mul_cancel₀ _ hq.ne']
    refine (sum_le_sum (fun n _ => hm n)).trans ?_
    simpa only [mul_sum,one_div,one_mul,inv_pow,div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hB.le).trans_eq (mul_comm B 2)
  have he : lineLaw (⋃ N, E N) ≤ ENNReal.ofReal q := by
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    have h := ENNReal.ofReal_le_ofReal (ht N)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  refine ⟨⋃ N, E N,(ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal hq.le),?_⟩
  intro p hp N
  have hE : p ∉ E N := fun h => hp (Set.mem_iUnion.mpr ⟨N,h⟩)
  have hV : ∀ n, 0 ≤ V n p ∧ F n p ≤ V n p :=
    not_not.mp (fun h => hE (Or.inr h))
  exact (sum_le_sum fun n _ => (hV n).2).trans (not_le.mp fun h => hE (Or.inl h)).le

end OracleCount.GridCone
