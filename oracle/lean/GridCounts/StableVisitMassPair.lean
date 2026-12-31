module
public import GridCounts.StableVisitMassBound
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # Comparing two assigned signed optima at microscopic widths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The assigned prices may depend on the mesh. The event covers every
choice of optimizer at these prices and every clipping width in the
interval. Use both one-sided estimates and one negative count bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_mass_pair {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ B : ℝ in atTop, ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β β' : ℝ, |β| ≤ a → |β'| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u β' p y m →
          ∀ d ∈ Icc (B/t^2) (B*√(√B)/t^2), ∀ f : ℝ → ℝ, Monotone f →
            (∀ z w, |f z-f w| ≤ |z-w|) →
            |longBridgeMass f d x j - longBridgeMass f d y m| ≤ ε*√(B/t^2) := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,hK,hneg⟩ := stable_negative_count hR hq'
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (stable_visit_mass_bound hR hε hq')
  filter_upwards [visit_mass_scale_root T₀] with B hB
  obtain ⟨T,hT,rfl⟩ := hB
  obtain ⟨a,ha,δ,hδ,h⟩ := hT₀ T hT
  let b := min a (min (1/2) (δ/K))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := (min_le_of_right_le (min_le_left _ _)).trans_lt (by norm_num)
  have hδ' : K*b ≤ δ := (le_div_iff₀' hK).mp (min_le_of_right_le (min_le_right _ _))
  refine ⟨b,hb,?_⟩
  filter_upwards [h,hneg,self_mem_nhdsWithin] with u h hneg hu k hk hl hr β β' hβ hβ' t
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr β (hβ.trans (min_le_left _ _))
  obtain ⟨F,hF,hf⟩ := h k hk hl hr β' (hβ'.trans (min_le_left _ _))
  obtain ⟨G,hG,hg⟩ := hneg k hk hr
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hy d hd f hm hLip
  have hs : T^8*√(√(T^8)) = T^10 := by
    have h₁ : √(T^8) = T^4 := by rw [show T^8 = (T^4)^2 by ring,sqrt_sq (by positivity)]
    have h₂ : √(T^4) = T^2 := by rw [show T^4 = (T^2)^2 by ring,sqrt_sq (by positivity)]
    rw [h₁,h₂]
    ring
  rw [hs] at hd
  have hnear {w : ℝ} {z : ℕ → ℝ} {n : ℕ} (hz : BridgeOpt k u w p z n) (hw : |w| ≤ b) :=
    let ho := bestPath_bridgeField.mp hz.2.2
    (signed_cost hk hu rfl hb' hw (hg p (fun h => hp (.inr (.inr h))))
      (ho.route hz.1 hz.2.1) ho).2.mono (mul_le_mul_of_nonneg_right hδ' hu.le)
  have hx' := bestPath_bridgeField.mp hx.2.2
  have hy' := bestPath_bridgeField.mp hy.2.2
  exact abs_sub_le_iff.mpr ⟨hf p (fun h => hp (.inr (.inl h))) (hy'.route hy.1 hy.2.1) hy'
    (hnear hx hβ) d hd f hm hLip,he p (fun h => hp (.inl h)) (hx'.route hx.1 hx.2.1) hx'
    (hnear hy hβ') d hd f hm hLip⟩

end OracleCount.GridCone
