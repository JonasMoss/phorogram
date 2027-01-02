module
public import GridCounts.StableLongBridgeWindow
public import GridCounts.StableBridgePin
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Large clipped-duration rewards under signed perturbations

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The positive and negative prices are on the same pinned bridge.
At all microscopic cutoffs D above t² times the fourth root of the
mesh, the clipped discrepancy is small at scale t / √D, including ties.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_long_bridge_signed {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let d := √(√u)
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β β' : ℝ⦄ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
          BridgeOpt k u β p x j → |β| ≤ a → BridgeOpt k u β' p y m → |β'| ≤ a →
          ∀ D ≥ d*t^2, √D * |bridgeClip t D x j - bridgeClip t D y m| ≤ ε*t := by
  obtain ⟨δ,hδ,hm⟩ := stable_long_bridge_mass hR hε (half_pos hq)
  obtain ⟨_,_,hc⟩ := stable_signed hR (half_pos hq)
  obtain ⟨a,ha,ha'⟩ := ((hc δ hδ).and self_mem_nhdsWithin).exists
  refine ⟨a,ha',?_⟩
  filter_upwards [hm,ha,self_mem_nhdsWithin] with u hm ha hu k hk hl hr
  change 0 < u at hu
  intro d t
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨E,hE,he⟩ := hm k hk hl hr
  obtain ⟨F,hF,hf⟩ := ha k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp β β' x y j m hx hβ hy hβ' D hD
  have hnear {w : ℝ} {z : ℕ → ℝ} {n : ℕ} (hz : BridgeOpt k u w p z n) (hw : |w| ≤ a) :=
    let hb := bestPath_bridgeField.mp hz.2.2
    (hf p (fun h => hp (Or.inr h)) hw (hb.route hz.1 hz.2.1) hb).2.mono (min_le_left _ _)
  have hΔ : d ≤ D/t^2 := (le_div_iff₀ (by positivity)).mpr hD
  have h := (he p (fun h => hp (Or.inl h)) (hnear hx hβ) (hnear hy hβ')).2
    (D/t^2) hΔ id monotone_id (fun _ _ => le_rfl)
  have hΔ' := hd.trans_le hΔ
  rw [longBridgeMass_id ht hΔ',longBridgeMass_id ht hΔ',div_mul_cancel₀ _ (by positivity),
    ← mul_sub,abs_mul,abs_of_pos hΔ'] at h
  have hD' := (show 0 < d*t^2 by positivity).trans_le hD
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hD')
  rw [← mul_assoc,mul_self_sqrt hD'.le]
  have h' := h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ) hε.le)
  rw [sqrt_div hD'.le,sqrt_sq ht.le] at h'
  field_simp at h'
  linarith only [h']

end OracleCount.GridCone
