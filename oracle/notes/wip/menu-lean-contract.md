# Long menus: Lean contract

The paper proofs are [score-knots.md](../score-knots.md), section 5 (Theorem 11), and [mesh-excess.md](../mesh-excess.md), sections 3 to 5. The plan is [menu-plan.md](../menu-plan.md), packages M4, M5 and M6. The statements below were elaborated with `sorry` as proof. They are targets, not results. Write `GridGeneral.phi` in full: inside other namespaces plain `phi` can mean `OracleCount.phi` of `H1Counts/Tree.lean`, a different function. The first version of `Defs.lean` had this error. The definitions are in `oracle/lean/ScoreWeight/Defs.lean`.

| Statement | Library | File prefix |
|---|---|---|
| `score_lower`, `score_attains`, `score_unique`, `score_order` | `ScoreWeight` | any |
| `mesh_excess_upper` | `MeshExcess` | `Upper` |
| `mesh_excess_lower` | `MeshExcess` | `Lower` |

```lean
import ScoreWeight.Defs
open MeasureTheory Set Filter OracleCount OracleCount.SharpRisk OracleCount.GridGeneral OracleCount.ScoreWeight
open OracleCount.GeneralPilot (unitVol)
open scoped Topology ENNReal
variable {f : ℝ → ℝ} {c c₁ c₂ : ℝ}

theorem score_lower (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c)
    (hφ : PhiLaw c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l := sorry
theorem score_attains (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hφ : PhiLaw c) :
    (∀ l, 1 < l → Placement (scoreMix f l) (1/√l)) ∧
    Tendsto (fun l : ℝ => √l * (placedConst f (deriv f) (scoreMix f l) l - freeConst f)) atTop
      (𝓝 (c * (scoreJ f)^(3/2:ℝ))) := sorry
theorem score_unique (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c)
    (hφ : PhiLaw c) {ρ : ℝ → ℝ} (hρ : Alloc ρ) (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) + ε)/√l) ≤ placeRisk f (deriv f) ρ l := sorry
theorem score_order (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c₁)
    (hφ : PhiOrder c₁ c₂) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop,
      (∀ ρ, Alloc ρ → ENNReal.ofReal (freeConst f + (c₁ * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l) ∧
      placedConst f (deriv f) (scoreMix f l) l ≤ freeConst f + (c₂ * (scoreJ f)^(3/2:ℝ) + ε)/√l := sorry
theorem mesh_excess_upper : ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r → GridGeneral.phi r - sharpC ≤ K/√r := sorry
theorem mesh_excess_lower : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c/√r ≤ GridGeneral.phi r - sharpC := sorry
```
