module

public import MenuLower.Main
import Mathlib.Tactic

/-! # Menus of histograms from menus of a Gaussian walk, with no loss in the constant

`MenuGap c` is a statement about a walk with normal steps only: r allowed knots per unit length cost
at least C + c/√r per unit length, for all large r, wherever the knots are. `menu_lower_of_gap`:
then the lower bound for every menu of histograms holds with the same c. `exists_gap`: some c > 0
has this property. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk GeneralPilot GridGeneral ScoreWeight

/-- The walk has m steps with variance d. A is a set of allowed knots in {0, …, m}, fixed before the
walk is seen; 0 is always allowed. A has at most r points per unit length. The bound is for long
walks (L ≤ md) on a mesh that is fine for r (dr ≤ η). -/
def MenuGap (c : ℝ) : Prop := ∃ R L η : ℝ, 0 < R ∧ 0 < η ∧
  ∀ {r d : ℝ} {m : ℕ} {A : Finset ℕ}, R ≤ r → 0 < d → d*r ≤ η → L ≤ m*d → m ∈ A →
    (A.card : ℝ) ≤ r*(m*d) → (sharpC + c/√r) * (m*d) ≤ barRisk A 1 1 d m

/-- Some positive c has the property. -/
theorem exists_gap : ∃ c > 0, MenuGap c := by
  obtain ⟨κ, hκ, c, hc, L, η, hη, H⟩ := natural_price
  refine ⟨c/2*√(c/2), by positivity, c/(2*κ^2), L, η*(c/2), by positivity, by positivity,
    fun {r d m A} hr hd hdr hL hm hA => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  have hs2 : √r^2 = r := Real.sq_sqrt hr0.le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = √(c/2)/√r := ⟨_, rfl⟩
  have h0 : 0 < θ := hθ ▸ by positivity
  have h2 : θ^2 = c/2/r := by rw [hθ, div_pow, hs2, Real.sq_sqrt (by positivity)]
  have h3 : θ ≤ κ := by
    refine (abs_le_of_sq_le_sq' ?_ hκ.le).2
    rw [h2, div_le_iff₀ hr0]
    rw [div_le_iff₀ (by positivity)] at hr
    linarith
  have h4 := H (B := {m}) (A := A) h0 h3 le_rfl hd (by rw [h2, ← mul_div_assoc, le_div_iff₀ hr0]; exact hdr) hL
    (Finset.mem_singleton_self m) (by simp)
  rw [Finset.singleton_union, Finset.insert_eq_of_mem hm] at h4
  have h5 : θ^3 * A.card ≤ c/2*θ*(m*d) := by
    refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_
    rw [pow_succ, h2]; field_simp
  have h6 : c/2*√(c/2)/√r = c/2*θ := by rw [hθ]; ring
  rw [h6]
  linarith

/-- The best trade between the number of knots and their price. Here c = 2s³. -/
theorem trade {s θ r : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hr : 0 < r) :
    3*s^2*θ ≤ 2*s^3/√r + θ^3*r := by
  have h1 : 0 < √r := Real.sqrt_pos.2 hr
  have h2 : √r^2 = r := Real.sq_sqrt hr.le
  have e : 2*s^3/√r + θ^3*r - 3*s^2*θ = (s - θ*√r)^2*(2*s + θ*√r)/√r := by
    rw [← h2, Real.sqrt_sq h1.le]; field_simp; ring
  have : 0 ≤ (s - θ*√r)^2*(2*s + θ*√r)/√r := by positivity
  linarith

/-- The gap gives the gain per price. -/
theorem MenuGap.natural {s c : ℝ} (hs : 0 < s) (h : MenuGap (2*s^3)) (hc : c < 3*s^2) :
    ∃ κ > 0, NaturalPrice κ c := by
  obtain ⟨R, L, η, hR, hη, H⟩ := h
  have hR' : 0 < √R := Real.sqrt_pos.2 hR
  have hg : 0 < 3*s^2 - c := sub_pos.2 hc
  refine ⟨min 1 (2*s/(3*√R)), lt_min one_pos (by positivity), max L (3/(3*s^2-c)),
    η/(R+3*s^2), by positivity, fun {θ ν d m B A} hθ hκ hν hd hd2 hL hm hB => ?_⟩
  have hθ1 : θ ≤ 1 := hκ.trans (min_le_left _ _)
  have hθ2 : 3*s^2*θ ≤ 2*s^3/√R := by
    have h1 := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
  have hl : 3/(3*s^2-c) ≤ m*d := (le_max_right _ _).trans hL
  have hl0 : 0 < (m:ℝ)*d := lt_of_lt_of_le (by positivity) hl
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hl0
  have hmA : m ∈ B ∪ A := Finset.mem_union_left _ hm
  have hcard : ((B ∪ A).card : ℝ) ≤ A.card + 3 := by
    have : ((B ∪ A).card : ℝ) ≤ 3 + A.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right hB _)
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (A.card + 3)/(m*d) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ by positivity
  have hql : q*(m*d) = A.card + 3 := by rw [hq]; field_simp
  have hA : θ^3*q*(m*d) - 3*θ^3 ≤ ν * A.card := by
    have h1 := mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg (α := ℝ) A.card)
    have h2 : θ^3*q*(m*d) = θ^3*(A.card+3) := by rw [mul_assoc, hql]
    linarith
  have hfree : sharpC*(m*d) ≤ barRisk (B ∪ A) 1 1 d m :=
    (sharpC_mul_le hd hm0).trans (modelRisk_le_bar hm0 hmA 1 zero_le_one hd.le)
  have key : (sharpC + 3*s^2*θ)*(m*d) - 3*θ^3 ≤ barRisk (B ∪ A) 1 1 d m + ν*A.card := by
    rcases le_total (3*s^2) (θ^2*q) with h1 | h1
    · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hθ.le) hl0.le
      linarith
    · have hd3 : ∀ r, θ^2*r ≤ R+3*s^2 → 0 < r → d*r ≤ η := fun r h2 hr => by
        refine (mul_le_mul_of_nonneg_right hd2 hr.le).trans ?_
        rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 hη.le
      have hθs : θ^2 ≤ 1 := pow_le_one₀ hθ.le hθ1
      rcases le_total R q with h2 | h2
      · have h3 := H h2 hd (hd3 q (by linarith) hq0) ((le_max_left _ _).trans hL) hmA
          (hcard.trans_eq hql.symm)
        have h4 := mul_le_mul_of_nonneg_right (trade hs hθ hq0) hl0.le
        linarith
      · have h3 := H le_rfl hd (hd3 R (by nlinarith [sq_nonneg s]) hR)
          ((le_max_left _ _).trans hL) hmA
          (hcard.trans (hql.symm.le.trans (mul_le_mul_of_nonneg_right h2 hl0.le)))
        have h4 := mul_le_mul_of_nonneg_right hθ2 hl0.le
        have h5 : 0 ≤ θ^3*q*(m*d) := by positivity
        linarith
  have h1 : 3 ≤ (3*s^2-c)*(m*d) := by rwa [div_le_iff₀' hg] at hl
  have h2 : 3*θ^3 ≤ (3*s^2-c)*(m*d)*θ := by
    have h3 : θ^3 ≤ θ := by
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ hθ.le hθ1 : θ^2 ≤ 1) hθ.le
      linarith
    exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (mul_le_mul_of_nonneg_right h1 hθ.le)
  linarith

/-- **The histogram bound from the bound for the walk, with the same constant.** It is enough that
every smaller positive constant has the gap. -/
theorem menu_lower_of_gap {c : ℝ} (hc : 0 < c) (h : ∀ c', 0 < c' → c' < c → MenuGap c')
    {f : ℝ → ℝ} (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n := by
  -- c = 2s³, and x runs up to s
  obtain ⟨s, hs, hsc⟩ : ∃ s > 0, 2*s^3 = c := by
    refine ⟨(c/2)^(1/3:ℝ), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; ring
  have hJ : Continuous fun x : ℝ => 2*x^3 * (scoreJ f)^(3/2:ℝ) := by fun_prop
  have h1 := ((hJ.tendsto s).mono_left (nhdsWithin_le_nhds (s := Iio s))).eventually_const_lt
    (show 2*s^3 * (scoreJ f)^(3/2:ℝ) - ε/2 < _ by linarith)
  obtain ⟨x, h2, hx0, hxs⟩ := (h1.and (Ioo_mem_nhdsLT hs)).exists
  obtain ⟨y, hxy, hys⟩ := exists_between hxs
  have hy : 0 < y := hx0.trans hxy
  have hgap := h (2*y^3) (by positivity) (hsc ▸ by gcongr)
  obtain ⟨κ, hκ, H⟩ := hgap.natural hy (c := 3*x^2) (by gcongr)
  have hx2 : 2/3*(3*x^2)*√(3*x^2/3) = 2*x^3 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0), Real.sqrt_sq hx0.le]; ring
  filter_upwards [ModelGain.menu hκ (by positivity) (H.model hκ) hf (half_pos hε)] with l h3
  filter_upwards [h3] with n h4 M hM hcard
  refine le_trans ?_ (h4 M hM hcard)
  rw [hx2]
  rw [hsc] at h2
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg l))

end OracleCount.MenuLower
