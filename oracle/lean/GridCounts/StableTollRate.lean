module
public import GridCounts.StableTollAtoms
public import GridCounts.StableBridgeUniform
import Mathlib.Tactic

/-! # A rate gap forces large charges on sparse sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare the count gap at h to the gain at twice that price. Allow
an arbitrarily large fixed threshold before the mesh and every
initial width cutoff, including zero, on the same sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ C ≥ (0:ℝ), ∀ A > (0:ℝ), ∀ η > (0:ℝ),
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        6*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(m*k:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          (∀ P : Finset ℝ, viaSites P x j →
            ((tollSupport S 0 (u*(m*k:ℕ)) (linePath p) v P).card:ℝ) ≤ η*L*t) ∧
          ∀ D ∈ Icc 0 (C/t^2),
            v*(ε*L*t) < tollTail S 0 (u*(m*k:ℕ)) (linePath p) D (C/t^2) x j v (A*v) := by
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_bridge_uniform hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR C hC A hA η hη
  obtain ⟨b,hb,hf⟩ := stable_toll_sparse hR hη hq'
  obtain ⟨c,hc,hg⟩ := stable_toll_atoms (C:=C) hR hε hq' hA
  refine ⟨min (1/2) (min b c/2),lt_min (by norm_num) (by positivity),?_⟩
  filter_upwards [hm,hf,hg,self_mem_nhdsWithin] with u hm hf hg hu k hl hr h hh ha hd t L S v
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v linePrice; positivity
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  have hn := Nat.mul_pos hm' hk
  have hL : 1 ≤ L := by
    have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hl)
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha
  have hh' : |h| < 1 := by rw [abs_of_pos hh]; linarith only [ha₁]
  have ha' : 2*h ≤ min b c := by linarith only [ha₂]
  obtain ⟨E,hE,he⟩ := hm k hl
  obtain ⟨F,hF,hf⟩ := hf (m*k) hn hL hr (2*h) (by positivity) (ha'.trans (min_le_left _ _))
  obtain ⟨G,hG,hg⟩ := hg (m*k) hn hL hr (2*h) (by positivity) (ha'.trans (min_le_right _ _))
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp'⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp'
  refine ⟨hf p hp₂ hx ox,?_⟩
  intro D hD
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu (-h) p
  obtain ⟨z,hz⟩ := bridgeOpt_attained hn hu h p
  have hl' := zero_lt_one.trans_le hL
  have hy' := (abs_le.mp (he p hp₁ hy (by rwa [abs_neg]))).1
  have hz' := (abs_le.mp (he p hp₁ hz hh')).2
  rw [mul_sub] at hd
  change 6*ε < bridgeRate u (-h) - bridgeRate u h at hd
  have hgap : 4*ε*L*t < lineBinsGap (m*k) u h p := by
    unfold lineBinsGap L t
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd hl') ht,hy',hz']
  have hp₀ := priceGain_support hn hu p 0 h
  have hp₁ := priceGain_support hn hu p h (2*h)
  rw [priceGain_zero,show lineBinsGap (m*k) u 0 p = 0 by simp [lineBinsGap],mul_zero] at hp₀
  have hs := (hg p hp₃ hx ox D hD.2 (A*v) ⟨by positivity,le_rfl⟩).2
  have hprice : linePrice u h = v/2 := by unfold v linePrice; ring
  rw [hprice] at hp₁
  change _ + (v-v/2)*_ ≤ _ at hp₁
  change priceGain (m*k) u (2*h) p - tollTail S 0 (u*(m*k:ℕ)) (linePath p)
    D (C/t^2) x j v (A*v) ≤ v*(ε*L*t) at hs
  linarith only [mul_lt_mul_of_pos_left hgap hv,hp₀,hp₁,hs]

end OracleCount.GridCone
