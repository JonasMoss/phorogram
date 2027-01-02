module

public import GridH1.SmallAll
public import GridH1.SpotOrder
public import GridH1.AllUpper
public import GridH1.FineLower

/-! # Reduction of the all-grid lower bound to the intermediate range

The lower tail through n^(3/4) and above each fixed positive fraction of n²
is already available for every nonuniform H¹ density. `FineGridLower` states
the intermediate estimate proved in FullCount. The fraction may depend on the failure probability.
Each grid is deterministic, so the three ranges can use the same failure budget. -/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridGeneral
variable {f : ℝ → ℝ}

/-- The intermediate lower tail on n^(3/4) ≤ G ≤ n²/D. -/
def FineGridLower (f : ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(3/4:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^2/D →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ δ

theorem countScale_nonneg {n G : ℕ} : 0 ≤ countScale n G := by
  unfold countScale gridOrder
  positivity

private theorem lower_tail_mono (h : H1Density f) {n G : ℕ} {c C S δ : ℝ}
    (hc : c ≤ C) (hC : 0 < C) (hs : countScale n G ≤ S)
    (ht : (iidLaw (densLaw f) n).real {X | gridMinOf f G X < C*S} ≤ δ) :
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G} ≤ δ := by
  have := h.prob
  refine (measureReal_mono fun X hx => ?_).trans ht
  exact lt_of_lt_of_le hx (mul_le_mul hc hs countScale_nonneg hC.le)

/-- The coarse lower tail includes bounded grids and allows zeros of the density. -/
theorem grid_coarse_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    0 < G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G} ≤ δ := by
  obtain ⟨a, ha, small⟩ := grid_small_all_probability h hne hδ
  obtain ⟨b, hb, mid⟩ := grid_lower_probability_all h hne hδ
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [small, mid] with n hs hm G hG hGn
  rcases le_total (G:ℝ) ((n:ℝ)^(1/3:ℝ)) with hg | hg
  · exact lower_tail_mono h (min_le_left _ _) ha (min_le_left _ _) (hs G hG hg)
  · exact lower_tail_mono h (min_le_right _ _) hb
      ((min_le_right _ _).trans (min_le_left _ _)) (hm G hg hGn)

theorem grid_coarse_mean (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*countScale n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c, hc, lo⟩ := grid_coarse_probability h hne (δ := 1/2) (by norm_num)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [lo] with n hl G hG hGn
  rw [div_mul_eq_mul_div]
  exact mean_half h (mul_nonneg hc.le countScale_nonneg) (hl G hG hGn)

/-- Matching mean bounds through n^(3/4) for strictly positive densities. -/
theorem grid_coarse_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    0 < G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*countScale n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*countScale n G := by
  obtain ⟨c, hc, lo⟩ := grid_coarse_mean h hne
  obtain ⟨C, hC, up⟩ := grid_min_upper_all h h0
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [lo] with n hl G hG hGn
  exact ⟨hl G hG hGn, up n G⟩

/-- A single lower tail estimate, uniform in deterministic G. -/
theorem grid_min_lower_all_probability (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (gap : FineGridLower f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G} ≤ δ := by
  obtain ⟨a, ha, coarse⟩ := grid_coarse_probability h hne hδ
  obtain ⟨b, D, hb, hD, mid⟩ := gap δ hδ
  have hD' : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨c, hc, fine⟩ := grid_quadratic_probability h hne (D := 1/D) (by positivity)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), ?_⟩
  filter_upwards [coarse, mid, fine δ hδ] with n hs hm hf G hG
  rcases le_total (G:ℝ) ((n:ℝ)^(3/4:ℝ)) with hg | hg
  · exact lower_tail_mono h (min_le_left _ _) ha le_rfl (hs G hG hg)
  rcases le_total (G:ℝ) ((n:ℝ)^2/D) with hu | hu
  · exact lower_tail_mono h ((min_le_right _ _).trans (min_le_left _ _)) hb
      ((min_le_right _ _).trans (min_le_left _ _)) (hm G hg hu)
  · exact lower_tail_mono h ((min_le_right _ _).trans (min_le_right _ _)) hc
      ((min_le_right _ _).trans (min_le_right _ _)) (hf G (by rwa [one_div, inv_mul_eq_div]))

theorem grid_min_lower_all (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (gap : FineGridLower f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    c*countScale n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c, hc, lo⟩ := grid_min_lower_all_probability h hne gap (δ := 1/2) (by norm_num)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [lo] with n hl G hG
  rw [div_mul_eq_mul_div]
  exact mean_half h (mul_nonneg hc.le countScale_nonneg) (hl G hG)

/-- Conditional on the intermediate lower tail, the least occupied mean has order
min(G, n^(4/15) G^(1/5), n^(2/3)) over all grids. -/
theorem grid_min_order_all (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (gap : FineGridLower f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    c*countScale n G ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*countScale n G := by
  obtain ⟨c, hc, lo⟩ := grid_min_lower_all h hne gap
  obtain ⟨C, hC, up⟩ := grid_min_upper_all h h0
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [lo] with n hl G hG
  exact ⟨hl G hG, up n G⟩

/-- The two tails together cost at most δ for each deterministic grid. -/
theorem grid_min_order_probability_all (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (gap : FineGridLower f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G ∨
      C*countScale n G ≤ gridMinOf f G X} ≤ δ := by
  have := h.prob
  obtain ⟨c, hc, lo⟩ := grid_min_lower_all_probability h hne gap (half_pos hδ)
  obtain ⟨C, hC, up⟩ := grid_min_upper_tail h h0 (half_pos hδ)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [lo, eventually_gt_atTop 0] with n hl hn G hG
  exact (measureReal_union_le _ _).trans
    ((add_le_add (hl G hG) (up n G hn hG)).trans_eq (add_halves δ))

/-- Between the two cutoffs, the minimum defining countScale selects gridOrder. -/
theorem countScale_eq_gridOrder {n G : ℕ} (hn : 0 < n)
    (hl : (n:ℝ)^(1/3:ℝ) ≤ G) (hu : (G:ℝ) ≤ (n:ℝ)^2) :
    countScale n G = gridOrder n G := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hl
  have hcube : (n:ℝ) ≤ (G:ℝ)^3 := by rw [(cube_scale n).2.1]; gcongr
  have h1 : gridOrder n G ≤ G := by
    calc gridOrder n G ≤ ((G:ℝ)^3)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ) := by unfold gridOrder; gcongr
      _ = G := by rw [← rpow_natCast, ← rpow_mul hg'.le, ← rpow_add hg']; norm_num
  have h2 : gridOrder n G ≤ (n:ℝ)^(2/3:ℝ) := by
    calc gridOrder n G ≤ (n:ℝ)^(4/15:ℝ)*((n:ℝ)^2)^(1/5:ℝ) := by unfold gridOrder; gcongr
      _ = _ := by rw [← rpow_natCast, ← rpow_mul hn'.le, ← rpow_add hn']; norm_num
  rw [countScale, min_eq_left h2, min_eq_right h1]

/-- The intermediate estimate is equivalent to the full uniform lower tail. -/
theorem fineGridLower_iff (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    FineGridLower f ↔ ∀ δ > 0, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*countScale n G} ≤ δ := by
  refine ⟨fun gap _ hδ => grid_min_lower_all_probability h hne gap hδ, ?_⟩
  intro hall δ hδ
  obtain ⟨c, hc, lo⟩ := hall δ hδ
  refine ⟨c, 1, hc, le_rfl, ?_⟩
  filter_upwards [lo, eventually_gt_atTop 0] with n hlo hn G hl hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hl
  have hl' : (n:ℝ)^(1/3:ℝ) ≤ G := (rpow_le_rpow_of_exponent_le hn' (by norm_num)).trans hl
  rw [div_one] at hu
  rw [← countScale_eq_gridOrder hn hl' hu]
  exact hlo G (by exact_mod_cast hg)

end OracleCount.GridH1
