import MenuSharp.Gap
import Mathlib.Tactic

/-! # A nearly best menu uses nearly all the points that it may have

First half of Corollary 2 of `oracle/notes/uneven-menus.md`, on a mesh. `menu_count` follows from
`menu_gap`: a menu with fewer points pays for them. -/

open Filter MeasureTheory
noncomputable section
namespace OracleCount.SmallClaims
open MenuSharp MenuLower PhiFinite SharpRisk

/-- For ε > 0 there is a number c₁ above the sharp constant c = `lawC` such that every menu with
at most r points per unit of length and mean cost at most C + c₁/√r has at least (1-ε)r points per
unit of length. Here r and the length of the walk are large and the mesh d is fine for r. -/
theorem menu_count {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ c₁ R L η : ℝ, lawC < c₁ ∧ 0 < R ∧
    0 < η ∧ ∀ {r d : ℝ} {m : ℕ} {A : Finset ℕ}, R ≤ r → 0 < d → d*r ≤ η → L ≤ m*d → 0 < m →
      m ∈ A → barRisk A 1 1 d m ≤ (sharpC + c₁/√r)*(m*d) → (1-ε)*(r*(m*d)) < A.card := by
  have hC := lawC_pos
  have h1 : 0 < 1-ε := by linarith
  have hs : 0 < √(1-ε) := Real.sqrt_pos.2 h1
  have hs1 : √(1-ε) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  -- c₁ lies between c and c/√(1-ε), and c' = c₂√(1-ε) < c for a c₂ above c₁
  obtain ⟨c₂, a1, a2⟩ := exists_between ((lt_div_iff₀ hs).2 (by nlinarith) : lawC < lawC/√(1-ε))
  obtain ⟨c₁, b1, b2⟩ := exists_between a1
  rw [lt_div_iff₀ hs] at a2
  obtain ⟨R, L, η, hR, hη, H⟩ := menu_gap (mul_pos (hC.trans a1) hs) a2
  refine ⟨c₁, R/(1-ε), L, η, b1, by positivity, hη, fun {r d m A} hr hd hdr hL hm hA hc => ?_⟩
  by_contra! hcard
  rw [div_le_iff₀ h1] at hr
  have hr0 : 0 < r := pos_of_mul_pos_left (hR.trans_le hr) h1.le
  have hmd : 0 < m*d := mul_pos (by exact_mod_cast hm) hd
  have h2 := H (r := r*(1-ε)) hr hd (by nlinarith [mul_pos hd hr0]) hL hA
    (hcard.trans_eq (by ring))
  rw [Real.sqrt_mul hr0.le, mul_div_mul_right _ _ hs.ne'] at h2
  have h3 := le_of_mul_le_mul_right (h2.trans hc) hmd
  have h4 : c₁/√r < c₂/√r := div_lt_div_of_pos_right b2 (Real.sqrt_pos.2 hr0)
  linarith

/-- The menu q, 2q, …, Mq. -/
def evenMenu (q M : ℕ) : Finset ℕ := (Finset.range M).image fun i => q*(i+1)

theorem evenMenu_card {q : ℕ} (hq : 0 < q) (M : ℕ) : (evenMenu q M).card = M := by
  rw [evenMenu, Finset.card_image_of_injective _ fun a b h => by
    have := Nat.eq_of_mul_eq_mul_left hq h; omega, Finset.card_range]

/-- Equal spacing costs at most the mesh with cells of width qd. -/
theorem evenMenu_risk {q M : ℕ} (hq : 0 < q) (hM : 0 < M) {d : ℝ} (hd : 0 < d) :
    barRisk (evenMenu q M) 1 1 d (q*M) ≤ modelRisk 1 1 (q*d) M := by
  have hmem (j : ℕ) (h0 : 0 < j) (h : j ≤ M) : q*j ∈ evenMenu q M :=
    Finset.mem_image.2 ⟨j-1, Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h0]⟩
  have h1 : modelRisk 1 1 (q*d) M =
      ∫ g, opt (modelCost 1 1 (q*d) (groupSum q g)) M ∂gaussLaw := by
    rw [modelRisk]
    conv_lhs => rw [← gaussLaw_group hq]
    exact integral_map (groupSum_measurable q).aemeasurable
      (modelOpt_measurable _ _ _ _).aestronglyMeasurable
  rw [h1, barRisk]
  refine integral_mono (barModel_int (Nat.mul_pos hq hM) (hmem M hM le_rfl) 1 zero_le_one hd.le)
    ?_ fun g => ?_
  · have := modelOpt_integrable 1 1 (q*d) M
    rw [← gaussLaw_group hq] at this
    exact this.comp_measurable (groupSum_measurable q)
  refine (opt_refine _ hq M).trans (opt_mono fun i j hij hj => ?_)
  rw [barCost_mem (hmem j (by omega) hj), modelCost_group 1 1 d hq g i j hij]

/-- Equal spacing meets the hypotheses of `menu_count` for every c₁ above the sharp constant. -/
theorem even_menu_near {c₁ : ℝ} (hc : lawC < c₁) : ∀ᶠ r : ℝ in atTop, ∀ (q : ℕ), 0 < q →
    ∀ᶠ M : ℕ in atTop, barRisk (evenMenu q M) 1 1 (1/(r*q)) (q*M) ≤
      (sharpC + c₁/√r)*((q*M : ℕ)*(1/(r*q))) := by
  filter_upwards [phi_limit.eventually_lt_const hc, eventually_gt_atTop 0] with r h1 hr q hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hs := Real.sqrt_pos.2 hr
  have h2 : GridGeneral.phi r < sharpC + c₁/√r := by
    have : GridGeneral.phi r - sharpC < c₁/√r := by rw [lt_div_iff₀ hs]; linarith
    linarith
  have h3 := GridGeneral.gridC_tendsto 1 zero_le_one (one_div_pos.2 hr)
  filter_upwards [h3.eventually_lt_const h2, eventually_gt_atTop 0] with M h4 hM
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have e : (q:ℝ)*(1/(r*q)) = 1/r := by field_simp
  refine (evenMenu_risk hq hM (by positivity)).trans ?_
  rw [e]
  rw [div_lt_iff₀ (by positivity)] at h4
  refine h4.le.trans_eq ?_
  push_cast; field_simp

end OracleCount.SmallClaims
