module

public import MeshExcess.UpperMain
public import MeshExcess.LowerMain
public import ScoreWeight.Main

/-! # The excess of a mesh has order r^{-1/2}, and what follows for long menus

`mesh_excess_order` joins `mesh_excess_upper` and `mesh_excess_lower`. `menu_order` is
`ScoreWeight.score_order` without its hypothesis. -/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public section
namespace OracleCount.MeshExcess
open ScoreWeight GridGeneral

/-- **The excess of a mesh.** With r mesh points per unit length the least mean cost exceeds the
least mean cost over free knots by an amount of the exact order r^{-1/2}. -/
theorem mesh_excess_order : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ PhiOrder c₁ c₂ := by
  obtain ⟨c, hc, h1⟩ := mesh_excess_lower
  obtain ⟨K, h2⟩ := mesh_excess_upper
  exact ⟨c, K, hc, fun r hr => ⟨h1 r hr, h2 r hr⟩⟩

/-- **The price of a long menu has order l^{-1/2}.** A menu has about l n^{1/3} allowed knots with
density ρ. Its limiting risk is `placeRisk`, that of free knots is `freeConst`, and
J = ∫ f^{1/3}|f'|^{2/3}. For large l no density ρ has an excess below (c₁ J^{3/2} - ε)/√l, and the
score weight with a small uniform share has excess at most (c₂ J^{3/2} + ε)/√l. The constants do
not depend on f. -/
theorem menu_order : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ f : ℝ → ℝ, H1Density f →
    (¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) → ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℝ in atTop,
      (∀ ρ, Alloc ρ → ENNReal.ofReal (freeConst f + (c₁ * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l) ∧
      placedConst f (deriv f) (scoreMix f l) l ≤
        freeConst f + (c₂ * (scoreJ f)^(3/2:ℝ) + ε)/√l := by
  obtain ⟨c₁, c₂, hc, hφ⟩ := mesh_excess_order
  exact ⟨c₁, c₂, hc, fun _ h hne _ hε => score_order h hne hc hφ hε⟩

end OracleCount.MeshExcess
