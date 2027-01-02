module
public import GridCounts.StableTollCoreMargin
import Mathlib.Tactic

/-! # An equivalent criterion using only full reference intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Shrink the outer cutoff before taking either limit. Monotonicity on
full intervals leaves room to pay for the two ends.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem StableTollCore.stableTollBand (hb : StableTollCore) : StableTollBand := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hb (ε/2) (half_pos hε)
  refine ⟨q/2,half_pos hq,(hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨hm,hm'⟩
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  let R := (m:ℝ)*(2*m)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm₁ (by linarith only [hm₁])
  obtain ⟨d,hd,δ,hδ,h₁⟩ := stable_toll_core_margin hR (half_pos hε) (half_pos hq)
  intro c hc
  obtain ⟨η,hη,h₂⟩ := hm c hc
  let b := min η (δ/2)
  have hb : 0 < b := lt_min hη (half_pos hδ)
  refine ⟨b,hb,?_⟩
  filter_upwards [h₂,Ioo_mem_nhdsGT hd] with h h₂ hh
  filter_upwards [h₁,h₂,Ioo_mem_nhdsGT one_pos,stable_large_scale.eventually_ge_atTop (2/δ)]
    with u h₁ h₂ hu ht
  let k := ⌈(m:ℝ)/u⌉₊
  obtain ⟨hk,hk₁,hk₂⟩ := jump_window_length hm₁ hu.1 hu.2.le
  have hL : 1 ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hk₁)
  have hU : ((m*k:ℕ):ℝ)*u ≤ R := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk₂ (Nat.cast_nonneg _)
  let t := (1/u)^((1:ℝ)/5)
  let K := ⌈c/h⌉₊
  let N := ⌈b*t⌉₊
  have ht₀ : 0 < t := by have := hu.1; unfold t; positivity
  have hK : 0 < K := Nat.ceil_pos.mpr (div_pos hc hh.1)
  have hN : (N:ℝ) ≤ δ*(((m*k:ℕ):ℝ)*u)*t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ.le hL) ht₀.le)
    have ht' : 2 ≤ δ*t := (div_le_iff₀' hδ).mp ht
    have hb' := mul_le_mul_of_nonneg_right (show b ≤ δ/2 from min_le_right ..) ht₀.le
    exact (Nat.ceil_lt_add_one (mul_pos hb ht₀).le).le.trans (by linarith only [hb',ht'])
  have hN' : N ≤ ⌈η*t⌉₊ := Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₀.le)
  obtain ⟨E,hE,he⟩ := h₁ (m*k) (Nat.mul_pos hm' hk) hL hU
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hE h₂).trans_eq (by ring)))
  intro p hp
  apply or_iff_not_imp_left.mpr
  intro hpe hpass
  obtain ⟨x,j,hx,ox,hcost⟩ := hpass
  have h₃ := he p hpe hx ox h hh.1 hh.2.le K N hK hN
  have h₄ := (hx.toll_pair_core_mono (sampleSites_finite 0 0 _ hu.1) _ _
    (le_refl K) hN').trans hcost
  refine hp ⟨x,j,hx,ox,h₃.trans ?_⟩
  exact (add_le_add_left h₄ _).trans_eq (by ring)

theorem noJump_iff_stableTollCore : NoJump ↔ StableTollCore :=
  noJump_iff_stableTollBand.trans ⟨StableTollBand.stableTollCore,StableTollCore.stableTollBand⟩

end OracleCount.GridCone
