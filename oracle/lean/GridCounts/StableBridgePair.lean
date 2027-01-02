module
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # A two-sample estimate for pinned Gaussian windows

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two marginal controls need no common centering assumption.
Their stationary rates may differ. Compare with the two-bridge
test in oracle/notes/micro-bridge.md §7.4.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeTypical (n : ℕ) (u z a ε : ℝ) (p : Path × Path) : Prop :=
  let t := (1/u)^((1:ℝ)/5)
  let L := (n:ℝ)*u
  |(lineBins n u z p:ℝ) - bridgeRate u z*L*t| ≤ ε*L*t ∧
  ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt n u β p x j → |β| ≤ a →
    ∀ D : ℝ, 0 < D → D ≤ a → |(j:ℝ) - bridgeClip t D x j| ≤ ε*L*t

theorem stable_bridge_pair {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ h : ℝ, |h| ≤ 1 → ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
      ∃ E : Set ((Path × Path) × (Path × Path)), (lineLaw.prod lineLaw).real E ≤ q ∧
        ∀ p ∉ E, bridgeTypical (m*k) u (-h) a ε p.1 ∧ bridgeTypical (m*k) u h a ε p.2 := by
  have hq' : 0 < q/4 := by positivity
  filter_upwards [stable_bridge_opt_clip hε hq',stable_bridge_lln hε hq']
    with m hm hl R hR
  obtain ⟨a,ha,hc⟩ := hm R hR
  refine ⟨a,ha,?_⟩
  filter_upwards [hc,hl] with u hc hl h hh k hk hr
  obtain ⟨E,hE,he⟩ := hc k hk hr
  obtain ⟨F,hF,hf⟩ := hl (-h) (by rwa [abs_neg]) k hk
  obtain ⟨G,hG,hg⟩ := hl h hh k hk
  let B := ((E ∪ F) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (E ∪ G))
  refine ⟨B,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    simp only [measureReal_def,Measure.prod_prod,measure_univ,mul_one,one_mul]
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF))
      ((measureReal_union_le _ _).trans (add_le_add hE hG))).trans_eq (by ring)
  · intro p hp
    have h₁ : p.1 ∉ E ∪ F := fun h => hp (Or.inl ⟨h,trivial⟩)
    have h₂ : p.2 ∉ E ∪ G := fun h => hp (Or.inr ⟨trivial,h⟩)
    exact ⟨⟨hf _ (fun h => h₁ (Or.inr h)),he _ (fun h => h₁ (Or.inl h))⟩,
      ⟨hg _ (fun h => h₂ (Or.inr h)),he _ (fun h => h₂ (Or.inl h))⟩⟩

end OracleCount.GridCone
