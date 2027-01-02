module
public import GridCounts.StableRimRule
public import GridCounts.StableRimPack
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Small time margins at bounded height differences

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the margin after the height threshold. One event controls
all near-optimal paths, including the adversarial choice of a rival
knot near an endpoint of a bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem rimBins_count {u s w H : ℝ} (hs : s ≤ w) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    (rimBins W u s H x j).card ≤ 1 + (ruleMarks (rimContact u w H) W x j).card := by
  let P := ruleMarks (rimContact u w H) W x j
  have h : rimBins W u s H x j ⊆ insert 0 (P.image Nat.succ) := by
    intro i hi
    obtain ⟨hi,z,hz,hm,h⟩ := mem_filter.mp hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ i =>
      have := mem_range.mp hi
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr (by omega),z,hz,hm.imp (fun h => h.trans hs) (fun h => h.trans hs),h⟩,rfl⟩)
  rw [add_comm 1]
  exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem stable_rim {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ s > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((rimBins (linePath p) u (s/t^2) (A/t^4) x j).card:ℝ) +
              (rimKnots (linePath p) (s/t^2) (A/t^4) x j y m).card ≤ ε*L*t := by
  let e := ε/16
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,hK,h₁⟩ := stable_near_budget hR hq'
  obtain ⟨w,hw,hQ⟩ := rimContact_rule (show 0 < markCut K e from exp_pos _) hA
  obtain ⟨a,ha,g,hg,h₂⟩ := stable_delete hR he hq'
  let s := min w (a^2)
  let δ := min 1 (min e g)
  have hδ : 0 < δ := lt_min one_pos (lt_min he hg)
  refine ⟨s,lt_min hw (by positivity),δ,hδ,?_⟩
  filter_upwards [h₁,h₂,sideRule_rare hK he hq',stable_large_scale.eventually_ge_atTop (1/e),
    self_mem_nhdsWithin] with u h₁ h₂ h₃ ht hu k hk hl hr
  change 0 < u at hu
  intro L t S
  let Q := rimContact u (w/t^2) (A/t^4)
  have ht' : 0 < t := by unfold t; positivity
  have hut : u*t^5 = 1 := (jump_units hu rfl).1
  obtain ⟨E,hE,he'⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr
  obtain ⟨G,hG,hg'⟩ := h₃ Q (hQ ht' hu hut) k hk
  refine ⟨(E ∪ F) ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hy
  simp only [Set.mem_union,not_or] at hp
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hle {z : ℝ} (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  have h₀ : δ*L*u ≤ L*u := by simpa using hle (min_le_left 1 (min e g))
  have hb := hf p hp.1.2 (hy.mono (hle ((min_le_right _ _).trans (min_le_right _ _))))
  have hm : ((ruleMarks Q (linePath p) x j).card:ℝ) ≤ e*t + 3*(δ*L*u*t^6) := by
    exact hx.test_count_le (sampleSites_finite _ _ _ hu) ht' hut
      (fun _ b c => Q (linePath p) b c)
      (fun _ _ hy hbest => (hg' p hp.2 (show |(-1:ℝ)| ≤ 1 by norm_num)
        hy.1 hbest (he' p hp.1.1 (hy.mono h₀))).le)
  rw [show δ*L*u*t^6 = δ*L*t by linear_combination δ*L*t*hut] at hm
  have h₄ : 1 ≤ e*t := (div_le_iff₀' he).mp ht
  have h₅ : e*t ≤ e*L*t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht'.le
  have h₆ : δ*L*t ≤ e*L*t := by
    have hd : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
    gcongr
  have hc := (Nat.cast_le (α := ℝ)).mpr (rimBins_count (u := u) (H := A/t^4)
    (div_le_div_of_nonneg_right (min_le_left w (a^2)) (sq_nonneg t)) (linePath p) x j)
  have hd := (Nat.cast_le (α := ℝ)).mpr (hx.1.rimKnots_le hy.1 hu
    (div_le_div_of_nonneg_right (min_le_right w (a^2)) (sq_nonneg t)) (linePath p) (A/t^4) (a/t^2))
  push_cast at hc hd
  have he' : ε*L*t = 16*(e*L*t) := by unfold e; ring
  linarith only [hb,hm,h₄,h₅,h₆,hc,hd,he']

end OracleCount.GridCone
