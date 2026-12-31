module
public import GridCounts.StableRegionalMass
import Mathlib.Tactic

/-! # A wide edge after most starts at each prescribed count scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the relative width before the count scale. The exceptional
sample event may depend on the scale. Every near-optimal route has a
single small set of exceptional starts for that scale.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset OracleCount.Penalised.Local

variable {R ε q : ℝ}

theorem stable_regional_near (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ t →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*t ∧ ∀ a ∉ I, a+N ≤ j →
          ∃ i, a ≤ i ∧ i < a+N ∧ c*(N:ℝ)^2/t^2 < x (i+1)-x i := by
  obtain ⟨ρ,hρ,δ,hδ,h₁⟩ := stable_regional_span hR (half_pos hε) (half_pos hq)
  obtain ⟨c,hc,h₂⟩ := stable_regional_truncated hR (half_pos hε) (half_pos hq) hρ
  have hR' := zero_lt_one.trans_le hR
  refine ⟨c,hc,δ,hδ,?_⟩
  filter_upwards [h₁,h₂,Ioo_mem_nhdsGT (by positivity : (0:ℝ) < (1/4)/(δ*R))]
    with u h₁ h₂ hu k hk hl hr t L N hN hn
  have hδ' : δ*L*u ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hu.1.le).trans ?_
    exact (lt_div_iff₀' (mul_pos hδ hR')).mp hu.2 |>.le
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr N hN hn
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr N hN hn
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  obtain ⟨I,hI,hi⟩ := he p (fun h => hp (Or.inl h)) hx
  obtain ⟨J,hJ,hj⟩ := hf p (fun h => hp (Or.inr h)) (hx.mono hδ')
  refine ⟨I ∪ J,?_,?_⟩
  · refine (Nat.cast_le.mpr (Finset.card_union_le I J)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hI hJ).trans_eq (by unfold t; ring)
  intro a ha hb
  obtain ⟨ha',ha''⟩ := not_or.mp (mt mem_union.mpr ha)
  exact hj a ha'' hb (hi a ha' hb).le

theorem stable_regional (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ t →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 (u*k) 0 (linePath p) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*t ∧ ∀ a ∉ I, a+N ≤ j →
          ∃ i, a ≤ i ∧ i < a+N ∧ c*(N:ℝ)^2/t^2 < x (i+1)-x i := by
  obtain ⟨c,hc,δ,hδ,h⟩ := stable_regional_near hR hε hq
  refine ⟨c,hc,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr t N hN hn
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr N hN hn
  refine ⟨E,hE,?_⟩
  intro p hp x j hx
  exact he p hp (hx.mono (by positivity))

end OracleCount.GridCone
