module
public import GridCounts.StableSparseBudget
public import GridCounts.StableSparseTurn
public import GridCounts.StableRimBudget
import Mathlib.Tactic

/-! # Endpoint visits on short subsequences of optimal routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge the complete batches to the path count. The incomplete batches cost at most one batch per retained bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem batch_sum_le {P m : ℕ} (hp : 0 < P) (N : ℕ → ℕ) :
    (∑ i ∈ range (m-1), N i) ≤ P*((∑ i ∈ range (m-1), N i / P)+m) := by
  have h (i : ℕ) (_ : i ∈ range (m-1)) : N i ≤ P*(N i / P+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (N i) P
    have := Nat.mod_lt (N i) hp
    omega
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le _ _) _)

def sparseCost (K J : ℝ) (d : ℕ) := (2+2*(d:ℝ))*J+K

theorem stable_sparse_pool {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ d : ℕ, ∀ J : ℝ, 0 < J →
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∀ A s : ℝ, 0 < A → 0 < s → ∀ P : ℕ, 0 < P → (exp 3-1)*(32*A*√s) ≤ P →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          Route S 0 (u*k) y m → (∀ i ≤ m, y i ∈ x '' Set.Iic j) →
          (m:ℝ) ≤ J*t/2^d →
          ((rimPool hu (s/t^2) (A/t^4) (linePath p) (routeEdges y m)).card:ℝ) ≤
            32*P*sparseCost K J d*t/2^d := by
  obtain ⟨K,hK,h⟩ := stable_sparse_budget hR (half_pos hq)
  refine ⟨K,hK,fun d J hJ => ?_⟩
  let C := sparseCost K J d / 2^d
  have hC : 0 < C := by unfold C sparseCost; positivity
  filter_upwards [h,sparsePath_rare hC (half_pos hq)] with u h h' hu k hk hl hr
  intro t S A s hA hs P hP hsmall
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr d
  let Q := fun n => rimMany hu (s/t^2) (A/t^4) (P*n)
  obtain ⟨F,hF,hf⟩ := h' Q (rimMany_chunk_rule hP ht hu (jump_units hu rfl).1 hs hA hsmall) k hk
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy hxy hm
  have hj : J ≤ sparseCost K J d := by
    unfold sparseCost
    nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hm' : (m:ℝ) ≤ C*t := by
    unfold C
    rw [div_mul_eq_mul_div]
    exact hm.trans (by gcongr)
  have hbudget : markBudget t y m ≤ C*t := by
    refine (he p (fun h => hp (Or.inl h)) (hx.turnNear_of_best
      (sampleSites_finite _ _ _ hu) hb (by positivity)) hy hxy).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2+2*(d:ℝ))) le_rfl).trans ?_
    unfold C sparseCost
    exact le_of_eq (by ring)
  let N := fun i => (rimPoints hu (s/t^2) (A/t^4) (linePath p) (y (i+1)) (y (i+2))).card
  have hn := hf p (fun h => hp (Or.inr h)) hy (hx.sparse_subturn hb hy hxy) hbudget
    (fun i => N i / P) (fun i _ => Nat.mul_div_le (N i) P)
  refine (Nat.cast_le.mpr ((hy.rimPool_card hu _ _ _).trans (batch_sum_le hP N))).trans ?_
  rw [Nat.cast_mul,Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hn hm') (Nat.cast_nonneg P)).trans_eq ?_
  unfold C
  ring

end OracleCount.GridCone
