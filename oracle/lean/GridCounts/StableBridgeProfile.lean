module
public import GridCounts.StableBridgeUniform
import Mathlib.Tactic

/-! # Uniform concentration of the clipped signed duration profile

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The center may depend on the mesh and on the price. All prices in
a neighborhood of zero, all small positive cutoffs, and all optimal
routes share one event.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_bridge_profile {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        let n := m*k
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt n u β p x j → |β| ≤ a →
            ∀ D : ℝ, 0 < D → D ≤ a →
              |bridgeClip t D x j - bridgeRate u β*L*t| ≤ ε*L*t := by
  filter_upwards [stable_bridge_opt_clip (half_pos hε) (half_pos hq),
    stable_bridge_uniform (half_pos hε) (half_pos hq)] with m hc hu R hR
  obtain ⟨a,ha,hc⟩ := hc R hR
  refine ⟨min a (1/2),lt_min ha (by norm_num),?_⟩
  filter_upwards [hc,hu] with u hc hu k hk hr
  obtain ⟨E,hE,he⟩ := hc k hk hr
  obtain ⟨F,hF,hf⟩ := hu k hk
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp β x j hx hβ D hD hd
  have h₁ := he p (fun h => hp (Or.inl h)) hx (hβ.trans (min_le_left _ _)) D hD
    (hd.trans (min_le_left _ _))
  have h₂ := hf p (fun h => hp (Or.inr h)) hx
    ((hβ.trans (min_le_right _ _)).trans_lt (by norm_num))
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ (j:ℝ) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end OracleCount.GridCone
