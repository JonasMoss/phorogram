module
public import GridCounts.StableVisitScale
import Mathlib.Tactic

/-! # Choosing the cut budget for one-sided pieces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the density of cuts before the mark budget and the strip width.
After fixing the width, the strip radius fits the prediction tolerance
on all sufficiently fine meshes.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_one_budget_small {ε B d M c₀ ρ : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hd : 0 < d) (hM : 0 ≤ M) (hc₀ : 0 < c₀) (hρ : ρ ≤ ε/64) :
    ∃ c > (0:ℝ), c ≤ c₀ ∧ ∀ C > (0:ℝ), ∃ η > (0:ℝ), ∀ L ≥ (1:ℝ), ∀ t > (0:ℝ),
      let T := ε*L*t
      let G := ρ*L*t
      T + 2*(G + (G/2 + (1+2*(3*(B/t^2))*t^2/d)*(4*(c*t+c*t)))) ≤
        3*T-(T+c*t)-4*(c*t)*M-η*(2*(C*t)) := by
  let A := 1+6*B/d
  let K := 1+4*M+16*A
  have hK : 0 < K := by unfold K A; positivity
  let c := min c₀ (ε/4/K)
  refine ⟨c,by unfold c; positivity,min_le_left _ _,fun C hC => ⟨ε/4/(2*C),by positivity,?_⟩⟩
  intro L hL t ht T G
  have hc : c*K*t ≤ ε/4*t :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp (min_le_right c₀ _)) ht.le
  have hg := mul_le_mul_of_nonneg_right hρ (show 0 ≤ L*t by positivity)
  have he : ε/4/(2*C)*(2*(C*t)) = ε/4*t := by field_simp
  have ha : 1+2*(3*(B/t^2))*t^2/d = A := by unfold A; field_simp; ring
  rw [ha,he]
  unfold K at hc
  unfold T G
  linarith only [hc,hg,mul_le_mul_of_nonneg_right hL (mul_pos hε ht).le,mul_pos hε ht]

theorem visit_one_budget {ε B d M : ℝ} (hε : 0 < ε) (hB : 0 < B) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ c > (0:ℝ), ∀ C > (0:ℝ), ∃ η > (0:ℝ), ∀ L ≥ (1:ℝ), ∀ t > (0:ℝ),
      let T := ε*L*t
      let G := ε/64*L*t
      T + 2*(G + (G/2 + (1+2*(3*(B/t^2))*t^2/d)*(4*(c*t+c*t)))) ≤
        3*T-(T+c*t)-4*(c*t)*M-η*(2*(C*t)) := by
  obtain ⟨c,hc,_,h⟩ := visit_one_budget_small hε hB hd hM zero_lt_one (le_refl (ε/64))
  exact ⟨c,hc,h⟩

theorem visit_one_precision {Q κ τ : ℝ} (hQ : 0 < Q) (hτ : 0 < τ) (hk : κ ≤ τ/4) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      4*(Q/t^2)^2+2*κ*√u ≤ τ*√u := by
  have hB := le_max_left (1:ℝ) Q
  filter_upwards [visit_scale_mesh_rate (show 0 < τ/8 by positivity) zero_lt_one hB
      (one_le_pow₀ hB),self_mem_nhdsWithin] with u h hu t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have h₁ := (div_le_div_of_nonneg_right (le_max_right (1:ℝ) Q) (sq_nonneg t)).trans h.1
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans h.2.2.2.2
  linarith only [h₂,mul_le_mul_of_nonneg_right hk (sqrt_nonneg u)]

end OracleCount.GridCone
