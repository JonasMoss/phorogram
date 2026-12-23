module

public import ScoreWeight.Upper
public import ScoreWeight.Unique

/-! # The score weight is the best density of allowed knots for long menus

φ(r) is the cost of a mesh with r knots per unit and C = `sharpC` that of free knots. The
hypothesis `PhiLaw c` says √r (φ(r) - C) → c. It is proved in `PhiFinite/LawFinal.lean`.

* `score_lower`: no density ρ has excess below (c J^(3/2) - ε)/√l for large l.
* `score_attains`: the score weight with a uniform share l^(-1/2) has excess ~ c J^(3/2)/√l.
* `score_unique`: every other fixed density has a larger constant.
* `score_order`: the version from bounds c₁/√r ≤ φ(r) - C ≤ c₂/√r (`PhiOrder`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {f ρ : ℝ → ℝ} {c c₁ c₂ κ : ℝ}

/-- A smaller constant gives a lower bound for all r > 0. -/
theorem PhiLaw.low (hφ : PhiLaw c) (hκ : 0 ≤ κ) (h : κ < c) :
    ∃ M, 0 ≤ M ∧ ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC := by
  obtain ⟨r₀, h1⟩ := eventually_atTop.1 (hφ.eventually (lt_mem_nhds h))
  refine excess_low (r₀ := r₀) hκ fun r hr h2 => ?_
  rw [div_le_iff₀' (Real.sqrt_pos.2 hr)]
  exact (h1 r h2).le

/-- A larger constant gives an upper bound for all r > 0. -/
theorem PhiLaw.up (hφ : PhiLaw c) (hκ : 0 ≤ κ) (h : c < κ) :
    ∃ K, 0 ≤ K ∧ ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2 := by
  obtain ⟨r₀, h1⟩ := eventually_atTop.1 (hφ.eventually (gt_mem_nhds h))
  refine excess_up (r₀ := r₀) hκ fun r hr h2 => ?_
  rw [le_div_iff₀' (Real.sqrt_pos.2 hr)]
  exact (h1 r h2).le

theorem PhiLaw.nonneg (hφ : PhiLaw c) : 0 ≤ c := by
  refine ge_of_tendsto hφ ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact mul_nonneg (Real.sqrt_nonneg r) (sub_nonneg.2 (sharpC_le_phi hr))

/-- The lower bound for every c, also c = 0. -/
theorem law_lower (h : H1Density f) (hJ : 0 < scoreJ f) (hφ : PhiLaw c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l := by
  set P := (scoreJ f)^(3/2:ℝ)
  have hP : 0 < P := by positivity
  obtain ⟨κ, M, hκ, hM, h1, h2⟩ : ∃ κ M, 0 ≤ κ ∧ 0 ≤ M ∧ c * P - ε/2 ≤ κ * P ∧
      ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC := by
    have h3 : (c - ε/(2*P)) * P = c * P - ε/2 := by field_simp
    rcases le_total 0 (c - ε/(2*P)) with h4 | h4
    · obtain ⟨M, hM, h5⟩ := hφ.low h4 (sub_lt_self _ (by positivity))
      exact ⟨_, M, h4, hM, h3.ge, h5⟩
    · refine ⟨0, 0, le_rfl, le_rfl, ?_, fun r hr => ?_⟩
      · rw [← h3]; exact mul_le_mul_of_nonneg_right h4 hP.le
      · rw [zero_div]; exact sub_nonneg.2 (sharpC_le_phi hr)
  filter_upwards [low_all h hJ hκ hM h2 (half_pos hε)] with l h3 ρ hρ
  refine le_trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)) (h3 ρ hρ)
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg l)

/-- **No density of allowed knots beats the excess c J^(3/2)/√l.** -/
theorem score_lower (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c)
    (hφ : PhiLaw c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  have _ := hc
  law_lower h (scoreJ_pos h hne) hφ hε

/-- For a placement bounded below `placeRisk` is the limit constant of the risk. -/
theorem h1_placeRisk_eq (h : H1Density f) {a l : ℝ} (hρ : Placement ρ a) (ha : 0 < a)
    (hl : 0 < l) :
    placeRisk f (deriv f) ρ l = ENNReal.ofReal (placedConst f (deriv f) ρ l) := by
  rw [← ext_placeRisk, hρ.placeRisk_eq h.dens ha hl, ext_placedConst]

theorem placed_nonneg (h : H1Density f) {a l : ℝ} (hρ : Placement ρ a) (ha : 0 < a)
    (hl : 0 < l) : 0 ≤ placedConst f (deriv f) ρ l := by
  rw [placedConst, intervalIntegral.integral_of_le zero_le_one]
  refine integral_nonneg_of_ae (μ := unitVol) ?_
  filter_upwards [h1_ae h, hρ.low] with x h1 h2
  exact gridC_nonneg _ h1.1 (one_div_pos.2 (mul_pos hl (ha.trans_le h2))).le

/-- **The score weight with a uniform share attains the bound.** -/
theorem score_attains (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hφ : PhiLaw c) :
    (∀ l, 1 < l → Placement (scoreMix f l) (1/√l)) ∧
    Tendsto (fun l : ℝ => √l * (placedConst f (deriv f) (scoreMix f l) l - freeConst f)) atTop
      (𝓝 (c * (scoreJ f)^(3/2:ℝ))) := by
  have hJ := scoreJ_pos h hne
  refine ⟨fun l hl => mix_placement h hJ hl, ?_⟩
  set P := (scoreJ f)^(3/2:ℝ)
  have hP : 0 < P := by positivity
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [law_lower h hJ hφ (half_pos (sub_pos.2 ha)), eventually_gt_atTop 1] with l h1 hl
    have hl0 : 0 < l := by linarith
    have hs := Real.sqrt_pos.2 hl0
    have hρ := mix_placement h hJ hl
    have h2 := h1 _ (hρ.alloc (one_div_pos.2 hs).le)
    rw [h1_placeRisk_eq h hρ (one_div_pos.2 hs) hl0,
      ENNReal.ofReal_le_ofReal_iff (placed_nonneg h hρ (one_div_pos.2 hs) hl0)] at h2
    have h3 := (div_le_iff₀' hs).1 (le_sub_iff_add_le'.2 h2)
    linarith
  · obtain ⟨κ, h1, h2⟩ := exists_between ((lt_div_iff₀ hP).2 ha)
    have hκ := hφ.nonneg.trans h1.le
    obtain ⟨K, hK, h3⟩ := hφ.up hκ h1
    have h4 := (lt_div_iff₀ hP).1 h2
    filter_upwards [up_mix h hJ hκ hK h3 (half_pos (sub_pos.2 h4)), eventually_gt_atTop 0]
      with l h5 hl
    have h6 := (le_div_iff₀' (Real.sqrt_pos.2 hl)).1 (sub_le_iff_le_add'.2 h5)
    linarith

/-- **Every other fixed density is strictly worse.** -/
theorem score_unique (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c)
    (hφ : PhiLaw c) {ρ : ℝ → ℝ} (hρ : Alloc ρ) (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) + ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  unique_low h (scoreJ_pos h hne) hc hφ hρ hd

/-- **The order of the excess.** Bounds of the order r^(-1/2) for φ - C suffice. -/
theorem score_order (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hc : 0 < c₁)
    (hφ : PhiOrder c₁ c₂) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop,
      (∀ ρ, Alloc ρ → ENNReal.ofReal (freeConst f + (c₁ * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l) ∧
      placedConst f (deriv f) (scoreMix f l) l ≤
        freeConst f + (c₂ * (scoreJ f)^(3/2:ℝ) + ε)/√l := by
  have hJ := scoreJ_pos h hne
  have hc₂ : 0 ≤ c₂ := by
    have := (hφ 1 le_rfl).1.trans (hφ 1 le_rfl).2
    rw [Real.sqrt_one, div_one, div_one] at this
    exact hc.le.trans this
  obtain ⟨M, hM, h1⟩ := excess_low (r₀ := 1) hc.le fun r _ hr => (hφ r hr).1
  obtain ⟨K, hK, h2⟩ := excess_up (r₀ := 1) hc₂ fun r _ hr => (hφ r hr).2
  exact (low_all h hJ hc.le hM h1 hε).and (up_mix h hJ hc₂ hK h2 hε)

end OracleCount.ScoreWeight
