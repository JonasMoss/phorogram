module
public import GridCounts.StableVisitMassPair
import Mathlib.Tactic

/-! # Clipped counts at large fixed microscopic widths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the identity weight and undo the physical units. The error is
small on the natural count scale t/√D even though the width D is
chosen before the price interval and the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_clip {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ B : ℝ in atTop, ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β β' : ℝ, |β| ≤ a → |β'| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u β' p y m →
          ∀ D ∈ Icc B (B*√(√B)), √D * |bridgeClip t D x j - bridgeClip t D y m| ≤ ε*t := by
  filter_upwards [stable_visit_mass_pair hR hε hq,eventually_gt_atTop (0:ℝ)] with B h hB
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr β β' hβ hβ' t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr β β' hβ hβ'
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy D hD
  have hd := hB.trans_le hD.1
  have hd' : 0 < D/t^2 := by positivity
  have h₁ := div_le_div_of_nonneg_right hD.1 (sq_nonneg t)
  have h₂ := div_le_div_of_nonneg_right hD.2 (sq_nonneg t)
  have e := he p hp hx hy _ ⟨h₁,h₂⟩ id monotone_id (fun _ _ => le_rfl)
  rw [longBridgeMass_id ht hd',longBridgeMass_id ht hd',div_mul_cancel₀ _ (by positivity),
    ← mul_sub,abs_mul,abs_of_pos hd'] at e
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hd)
  rw [← mul_assoc,mul_self_sqrt hd.le]
  have h' := e.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₁) hε.le)
  rw [sqrt_div hd.le,sqrt_sq ht.le] at h'
  field_simp at h'
  linarith only [h']

end OracleCount.GridCone
