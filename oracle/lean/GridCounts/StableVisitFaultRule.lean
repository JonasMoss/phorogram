module
public import GridCounts.StableVisitFault
public import GridCounts.StableVisitEndTail
public import GridCounts.StableVisitRoughRule
import Mathlib.Tactic

/-! # A single conditional test for unsuitable bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Reserve half the probability for excess contacts. Divide the rest
between the endpoints and the tests on both sides of each contact.
Both cutoffs work for every mesh.
-/

open Real MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitFault_rule {a Q A : ℝ} (ha : 0 < a) (hQ : 0 < Q) (hA : 0 < A) :
    ∃ H > (0:ℝ), ∃ N : ℕ, 0 < N ∧ ∀ {u t : ℝ}, 0 < t → ∀ hu : 0 < u, u*t^5 = 1 →
      SideRule a (visitFault hu (Q/t^2) (A/t^4) (H*√u) N) := by
  let α := a/(2*(1+2*(16*A*√Q)))
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨H,hH,htail⟩ := visitEnd_bound hα
  have he : 1 < exp 3 := one_lt_exp_iff.mpr (by norm_num)
  obtain ⟨P,hP⟩ := exists_nat_gt ((exp 3-1)*(32*A*√Q))
  have hp : 0 < P := Nat.cast_pos (α := ℝ) |>.mp
    ((mul_pos (sub_pos.mpr he) (by positivity)).trans hP)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 1 (2/(a/2))) he
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => by
    simpa [h] using (lt_of_le_of_lt (le_max_left _ _) hn)
  have hmany : 2/(exp 3)^n ≤ a/2 :=
    (div_le_comm₀ (by positivity) (half_pos ha)).mpr ((le_max_right _ _).trans hn.le)
  have hab : α + 2*α*(16*A*√Q) = a/2 := by
    unfold α
    field_simp
  refine ⟨H,hH,P*n,Nat.mul_pos hp hn',?_⟩
  intro u t ht hu hut
  have ht' : visitTailRule α u (H*√u) := by
    intro l b c d e hl hb hd hc
    exact htail hu hl hb hd hc
  have h := (ht'.side hu).either ((ht'.rough hα ht hu hut hQ hA).either
    (rimMany_chunk_rule hp ht hu hut hQ hA hP.le n))
  refine ⟨h.measurable,h.trace,?_⟩
  intro l b c hl hbc E hE
  exact (h.bound hl hbc E hE).trans (mul_le_mul_of_nonneg_left (by linarith only [hab,hmany])
    measureReal_nonneg)

end OracleCount.GridCone
