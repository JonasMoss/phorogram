module
public import GridCounts.StableReturnCount
import Mathlib.Tactic

/-! # Dependence of the return count on the error tolerance

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Reducing the target count by a factor ε reduces both the allowed
number of exceptional sites and the cost charged per missed turn
by this factor. The cost tolerance is thus proportional to ε².
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem return_budget {g ε B L t u v : ℝ} {M : ℕ} (hg : 0 < g) (hε : 0 < ε)
    (hB : 0 < B) (ht : 0 < t) (hut : u*t^5 = 1) (hM : 0 < M)
    (hv : v ≤ ε*g/8*√B/M*L*u) :
    2*(M:ℝ)*v/(g*B/t^6) ≤ ε/4*L*t/√B := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
    (by positivity)).trans_eq ?_
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp
  rw [sq_sqrt hB.le]
  ring

theorem stable_return_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∀ B : ℝ, 0 < B → B ≤ t^2 →
          ∀ A s : ℝ, 0 < A → 0 < s → A^2 ≤ c*ε*s*B →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ M : ℕ, 0 < M →
            ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
              BestPath S (fee (linePath p) id 0) x j →
              turnNear S 0 (u*k) (c*ε^2*√B/M*L*u) (linePath p) y m →
              let X := returnOpt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
              let Y := returnAlt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
              (X.card:ℝ) + Y.card ≤ ε*L*t/√B := by
  obtain ⟨c,hc,h⟩ := stable_returns_rate hR hq
  refine ⟨c/8,by positivity,fun {ε} hε he => ?_⟩
  have h₀ : 0 < ε/4 := by positivity
  filter_upwards [h h₀ (by linarith),self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  intro L t S B hb hB A s hA hs hab
  have ht : 0 < t := by unfold t; positivity
  have hab' : A^2 ≤ c*(ε/4)*s*B := by linarith only [hab,sq_nonneg A]
  obtain ⟨E,hE,he⟩ := h k hk hl hr B hb hB A s hA hs hab'
  refine ⟨E,hE,?_⟩
  intro p hp M hM x y j m hx hx' hy
  obtain ⟨U,hU,ha⟩ := he p hp
  obtain ⟨h₁,h₂⟩ := ha.count (sampleSites_finite _ _ _ hu) hx hx' hy.1
    (by positivity) (by positivity) M
  let g := 4*c*(ε/4)
  have hg : 0 < g := by unfold g; positivity
  have h₃ := return_budget hg hε hb ht (jump_units hu rfl).1 hM
    (show pathCost (fee (linePath p) id 0) y 0 m - segmentValue S 0 (u*k) (fee (linePath p) id 0)
      ≤ ε*g/8*√B/M*L*u from by
        rw [show ε*g/8 = c/8*ε^2 by unfold g; ring]
        exact sub_le_iff_le_add'.mpr hy.2)
  have h₄ : (U.card:ℝ) ≤ ε/4*L*t/√B := hU.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hl) ht.le) (by positivity))
  exact (add_le_add h₁ h₂).trans ((add_le_add (add_le_add h₄ h₃) (add_le_add h₄ h₃)).trans_eq
    (by ring))

end OracleCount.GridCone
