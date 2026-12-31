module
public import GridCounts.StableSideRare
public import GridCounts.StableHeightMiss
public import GridCounts.StableTriple
import Mathlib.Tactic

/-! # Rare near contacts along all near-optimal polygons

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The short-bin test passes through pruning. Charge the initial bin
separately and bound long bins by the log-width budget.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

variable {R u B t ε q : ℝ}

theorem sideBins_le (W : ℝ → ℝ) (u s h : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    (sideBins W u h x j).card ≤ 1 + (sideMarks W u s h x j).card + (longBins x j s).card := by
  let M := sideMarks W u s h x j
  have hsub : sideBins W u h x j ⊆ insert 0 (M.image Nat.succ) ∪ longBins x j s := by
    intro i hi
    obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hi
    rcases lt_or_ge s (x (i+1)-x i) with hw|hw
    · exact Finset.mem_union_right _ (mem_filter.mpr ⟨h₁,hw⟩)
    refine Finset.mem_union_left _ ?_
    cases i with
    | zero => exact mem_insert_self _ _
    | succ i =>
      have hi := mem_range.mp h₁
      exact mem_insert_of_mem (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hw,h₂⟩,rfl⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl))
  rw [add_comm 1]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl)

theorem stable_side (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            ((sideBins (linePath p) u (c/t^4) x j).card:ℝ) ≤ ε*L*t := by
  obtain ⟨K,hK,h⟩ := stable_near_budget hR (half_pos hq)
  let δ := min 1 (ε/6)
  have hd : 0 < δ := lt_min one_pos (by positivity)
  let B := exp (K/δ)
  have hB : 0 < B := exp_pos _
  let a := markCut K δ
  have ha : 0 < a := exp_pos _
  refine ⟨a/(8*√B),by positivity,δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,side_rare hB hK hd (half_pos hq),
    stable_large_scale.eventually (eventually_ge_atTop (1/δ))]
    with u hu h hr' ht' k hk hl hr
  change 0 < u at hu
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let H := a/(8*√B)/t^4
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  obtain ⟨F,hF,hf⟩ := hr' k hk
  have hδ : δ*L*u ≤ L*u :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (zero_le_one.trans hl) (min_le_left _ _)) hu.le
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  have hb := he p (fun h => hp (Or.inl h)) (hx.mono hδ)
  have hm : ((sideMarks (linePath p) u (B/t^2) H x j).card:ℝ) ≤ δ*t + 3*(δ*L*u*t^6) := by
    exact hx.test_count_le (sampleSites_finite _ _ _ hu) ht hut
      (fun _ b c => sideContact u (B/t^2) H (linePath p) b c)
      (fun _ _ hy hbest => (hf p (fun h => hp (Or.inr h)) (show |(-1:ℝ)| ≤ 1 by norm_num)
        hy.1 hbest (he p (fun h => hp (Or.inl h)) (hy.mono hδ))).le)
  rw [show δ*L*u*t^6 = δ*L*t by linear_combination δ*L*t*hut] at hm
  have h₁ : 1 ≤ δ*t := (div_le_iff₀' hd).mp ht'
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (sideBins_le (linePath p) u (B/t^2) H x j)
  push_cast at h₂
  have h₃ : δ*t ≤ δ*L*t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le hl) ht.le
  have h₄ : 6*δ*L*t ≤ ε*L*t := by
    have h₅ : 6*δ ≤ ε := by linarith only [show δ ≤ ε/6 from min_le_right _ _]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ (zero_le_one.trans hl)) ht.le
  linarith only [h₁,h₂,h₃,h₄,hm,mark_long ht hK hd hx.1.inc hb]

end OracleCount.GridCone
