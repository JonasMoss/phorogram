module
public import GridCounts.StableVisitApartError
public import GridCounts.StableVisitOrderedError
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # Disjoint strips capture the entire count discrepancy

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the span bound before the price. One exceptional set handles
all smaller blocks, all offsets and all small prices of both signs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_apart {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∃ a > (0:ℝ), K*a ≤ Q^3 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
        1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P, ∀ I : Finset ℕ,
              visitApartError b P r (linePath p) (Q/t^2) K x j y m I ≤ ε*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,hK,δ,hδ,hheavy⟩ := stable_visit_heavy hR hQ (half_pos hε) hq'
  obtain ⟨g,hg,hord⟩ := stable_visit_ordered_error hR hQ
    (show 0 < 8*Q^2 by positivity) one_pos (half_pos hε) hq'
  obtain ⟨_,_,hs⟩ := stable_signed hR hq'
  obtain ⟨v,hv,hv'⟩ := ((hs _ (lt_min hδ hg)).and self_mem_nhdsWithin).exists
  change 0 < v at hv'
  refine ⟨K,hK,min v (Q^3/K),lt_min hv' (by positivity),(le_div_iff₀' hK).mp (min_le_right _ _),?_⟩
  filter_upwards [hheavy,hord,hv,self_mem_nhdsWithin] with u hh ho hs hu k hk hl hr t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hh k hk hl hr
  obtain ⟨U,hU,h₁⟩ := ho k hk hl hr
  obtain ⟨V,hV,h₂⟩ := hs k hk hl hr
  refine ⟨E ∪ (U ∪ V),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hU hV))).trans_eq (by ring)),?_⟩
  intro p hp β hβ x y j m hxo hyo b hb P hP r hr I
  have ox := bestPath_bridgeField.mp hxo.2.2
  have oy := bestPath_bridgeField.mp hyo.2.2
  have rx := ox.route hxo.1 hxo.2.1
  have ry := oy.route hyo.1 hyo.2.1
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  have nx := rx.turnNear_of_best (sampleSites_finite _ _ _ hu) ox
    (show 0 ≤ δ*((k:ℝ)*u)*u by positivity)
  have ny := (h₂ p (fun h => hp (.inr (.inr h))) (hβ.trans (min_le_left _ _)) ry oy).2
  have hy := ny.mono (min_le_left _ _)
  have h₃ := he p (fun h => hp (.inl h)) nx (hy.mono (by gcongr; exact min_le_left _ _))
    b hb P hP r hr I
  have h₄ := h₁ p (fun h => hp (.inr (.inl h))) rx ox (hy.mono (by gcongr; exact min_le_right _ _))
    b hb P hP r hr I
  have hpr := visit_tube_price hu ht rfl hK (hβ.trans (min_le_right _ _))
  have hd := (le_div_iff₀ (sq_pos_of_pos ht)).mpr hP
  refine (rx.visit_apart_error ry ox oy hb (Nat.zero_lt_of_lt hr) hd hpr
    (h:=8*Q^2/t^4) (by exact le_of_eq (by ring)) I).trans ?_
  exact (add_le_add h₄ h₃).trans_eq (by ring)

end OracleCount.GridCone
