module
public import GridCounts.StableVisitScale
import Mathlib.Tactic

/-! # Choosing the splice budget before the mesh

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the height and time margins first. Pay for all the boundary
splits with the cut density, and choose the price after the mark
bound is known. Each part uses at most half the allowed excess.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local



theorem visit_return_budget {s δ B A ρ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hB : 0 < B)
    (hA : 1 ≤ A) (hρ : 0 < ρ) :
    ∃ c₀ > (0:ℝ), ∀ c ≤ c₀, ∀ C > (0:ℝ), ∃ a > (0:ℝ), ∀ ⦃u : ℝ⦄, 0 < u →
    ∀ L ≥ (1:ℝ), ∀ β : ℝ, |β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let G := ρ*L*t
      2*(c*t)*(4*(B/t^4)^2/(s/t^2)) + |linePrice u β| *(2*(C*t)) ≤ δ*L*u ∧
      G + (G + (G+G/2 + A*(4*(c*t)))) ≤ 5*G := by
  have hA' := zero_lt_one.trans_le hA
  let c₀ := min (ρ/(4*A)) (δ/2/(8*B^2/s))
  refine ⟨c₀,by unfold c₀; positivity,?_⟩
  intro c hc C hC
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp hc
  have hc₁ := (le_div_iff₀ (by positivity : 0 < 4*A)).mp hc₁
  have hc₂ := (le_div_iff₀ (by positivity : 0 < 8*B^2/s)).mp hc₂
  refine ⟨δ/2/(2*C),by positivity,?_⟩
  intro u hu L hL β hβ t G
  have ht : 0 < t := by unfold t; positivity
  have hβ := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hβ
  obtain ⟨ht₁,ht₂,_⟩ := jump_units hu (show t = _ from rfl)
  constructor
  · have e₁ : 2*(c*t)*(4*(B/t^4)^2/(s/t^2)) = c*(8*B^2/s)*u := by
      rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr ht₁]
      field_simp
      ring
    have e₂ : |linePrice u β| *(2*(C*t)) = |β| *(2*C)*u := by
      rw [linePrice,abs_mul,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
      linear_combination |β| * (2*C) * ht₂
    rw [e₁,e₂,← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hc₂,hβ,mul_le_mul_of_nonneg_left hL hδ.le]) hu.le
  unfold G
  linarith only [mul_le_mul_of_nonneg_right hc₁ ht.le,
    mul_le_mul_of_nonneg_right hL (mul_pos hρ ht).le,mul_pos hρ ht]

end OracleCount.GridCone
