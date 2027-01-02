module
public import GridCounts.StableVisitCoreGap
import Mathlib.Tactic

/-! # Sparse occupied blocks for two optimizers

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the occupied block estimate on both paths. The signed cost bound
puts them in the same near-optimal set for all sufficiently small prices.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_core_sparse {R ρ q : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ) (hq : 0 < q) :
    ∃ Q > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
              ((visitIndices (Q/t^2) 1 0 x j y m).card:ℝ) ≤ ρ*t := by
  obtain ⟨K,hK,hb⟩ := stable_visit_blocks hR (half_pos hq)
  obtain ⟨_,_,hs⟩ := stable_signed hR (half_pos hq)
  obtain ⟨a,hs,ha⟩ := ((hs 1 one_pos).and self_mem_nhdsWithin).exists
  change 0 < a at ha
  let M := 2*K/ρ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M^2,by positivity,a,ha,?_⟩
  filter_upwards [hb,hs,stable_large_scale.eventually_ge_atTop M,self_mem_nhdsWithin]
    with u hb hs ht hu k hk hl hr t
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  have hw : (↑(1:ℕ):ℝ)*(M^2/t^2) ≤ 1 := by
    rw [Nat.cast_one,one_mul,div_le_one (by positivity)]
    exact pow_le_pow_left₀ hM.le ht 2
  obtain ⟨E,hE,he⟩ := hb k hk hl hr (M^2/t^2) (by positivity) 1 one_pos hw
  obtain ⟨F,hF,hf⟩ := hs k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves _)),?_⟩
  intro p hp β hβ x y j m hxo hyo
  have hw' := hf p (fun h => hp (.inr h))
  have hv := he p (fun h => hp (.inl h))
  have ox := bestPath_bridgeField.mp hxo.2.2
  have oy := bestPath_bridgeField.mp hyo.2.2
  have hx := ox.route hxo.1 hxo.2.1
  have hy := oy.route hyo.1 hyo.2.1
  have nx := (hw' (show |(0:ℝ)| ≤ a by simpa using ha.le) hx ox).2.mono
    (min_le_right _ _)
  have ny := (hw' hβ hy oy).2.mono (min_le_right _ _)
  unfold visitIndices
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (hv nx 0 one_pos) (hv ny 0 one_pos)).trans_eq ?_
  rw [Nat.cast_one,one_mul,sqrt_div (sq_nonneg _),sqrt_sq hM.le,sqrt_sq ht'.le]
  unfold M
  field_simp
  ring

end OracleCount.GridCone
