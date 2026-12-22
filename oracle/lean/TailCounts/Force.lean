module

public import TailCounts.Line

/-! # Accurate centres forbid long bins

At a centre where both one-sided empirical masses have relative error at most 5 percent,
no nearly optimal bin extends far to both sides. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {l x r K m τ : ℝ}

/-- True mass of [l,r). -/
def mass (f : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ t in Ico l r, f t

theorem SquareDensity.mass_nonneg (hf : SquareDensity f) (l r : ℝ) : 0 ≤ mass f l r :=
  integral_nonneg hf.nonneg

theorem SquareDensity.mass_le_one (hf : SquareDensity f) (l r : ℝ) : mass f l r ≤ 1 := by
  rw [← hf.total]
  exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)

theorem SquareDensity.mass_split (hf : SquareDensity f) (hlx : l ≤ x) (hxr : x ≤ r) :
    mass f l x + mass f x r = mass f l r := setIntegral_Ico_split hf.integrable hlx hxr

theorem SquareDensity.mass_mono (hf : SquareDensity f) {l' r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    mass f l r ≤ mass f l' r' :=
  setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
    (ae_of_all _ fun _ ht => Ico_subset_Ico hl hr ht)

theorem mass_le_of_le (hf : Integrable f) {c : ℝ} (hlr : l ≤ r) (h : ∀ t ∈ Ico l r, f t ≤ c) :
    mass f l r ≤ c * (r - l) := by
  refine (setIntegral_mono_on hf.integrableOn (integrableOn_const (by simp)) measurableSet_Ico h).trans
    (le_of_eq ?_)
  simp [Real.volume_real_Ico_of_le hlr, mul_comm]

theorem le_mass_of_le (hf : Integrable f) {c : ℝ} (hlr : l ≤ r) (h : ∀ t ∈ Ico l r, c ≤ f t) :
    c * (r - l) ≤ mass f l r := by
  refine le_trans (le_of_eq ?_)
    (setIntegral_mono_on (integrableOn_const (by simp)) hf.integrableOn measurableSet_Ico h)
  simp [Real.volume_real_Ico_of_le hlr, mul_comm]

/-- Every interval ending or starting at x with expected count at least K has relative
error at most 5 percent. -/
structure Accurate (f : ℝ → ℝ) (X : Fin n → ℝ) (K x : ℝ) : Prop where
  left : ∀ l < x, K ≤ n * mass f l x → |sampleMass X l x - mass f l x| ≤ mass f l x / 20
  right : ∀ r > x, K ≤ n * mass f x r → |sampleMass X x r - mass f x r| ≤ mass f x r / 20

/-- The tail shape. Nothing is assumed about f on (-∞,0]. -/
structure TailShape (f : ℝ → ℝ) (x₁ : ℝ) : Prop where
  anti : AntitoneOn f (Ioi 0)
  half : ∀ x ≥ x₁, f (2 * x) ≤ 3 / 5 * f x

/-- The split gain when the left average is at least c, the right one at most 0.8c,
and both empirical masses are within 5 percent. -/
theorem gain_of_accurate (X : Fin n → ℝ) (hf : Integrable f) {c δ : ℝ} (hc : 0 ≤ c)
    (hlx : l < x) (hxr : x < r) (hδ : 0 < δ) (ha : δ ≤ x - l) (hb : δ ≤ r - x)
    (hp : c * (x - l) ≤ mass f l x) (hq : mass f x r ≤ 4 / 5 * c * (r - x))
    (hq0 : 0 ≤ mass f x r)
    (h₁ : |sampleMass X l x - mass f l x| ≤ mass f l x / 20)
    (h₂ : |sampleMass X x r - mass f x r| ≤ mass f x r / 20) :
    δ * c ^ 2 / 100 ≤ binValue f X l r - binValue f X l x - binValue f X x r := by
  rw [split_identity X hf hlx hxr]
  change _ ≤ _ * (_ * (2 * (mass f l x / (x - l) - mass f x r / (r - x)) - _))
  unfold sampleHeight
  have ha0 : 0 < x - l := sub_pos.mpr hlx
  have hb0 : 0 < r - x := sub_pos.mpr hxr
  generalize x - l = a at *
  generalize r - x = b at *
  generalize mass f l x = p at *
  generalize mass f x r = q at *
  generalize sampleMass X l x = p' at *
  generalize sampleMass X x r = q' at *
  have hu : c ≤ p / a := (le_div_iff₀ ha0).mpr hp
  have hv : q / b ≤ 4 / 5 * c := (div_le_iff₀ hb0).mpr hq
  have hv0 : 0 ≤ q / b := div_nonneg hq0 hb0.le
  have e₁ : |p' / a - p / a| ≤ p / a / 20 := by
    rw [← sub_div, abs_div, abs_of_pos ha0, div_right_comm]
    exact div_le_div_of_nonneg_right h₁ ha0.le
  have e₂ : |q' / b - q / b| ≤ q / b / 20 := by
    rw [← sub_div, abs_div, abs_of_pos hb0, div_right_comm]
    exact div_le_div_of_nonneg_right h₂ hb0.le
  generalize p / a = u at *
  generalize q / b = v at *
  generalize p' / a = u' at *
  generalize q' / b = v' at *
  obtain ⟨a1, a2⟩ := abs_le.mp e₁
  obtain ⟨b1, b2⟩ := abs_le.mp e₂
  have hd : c / 5 ≤ u - v := by linarith
  have hD : |(u' - v') - (u - v)| ≤ 9 / 20 * (u - v) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ((u' - v') - (u - v)) ^ 2 ≤ (9 / 20 * (u - v)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hd2 : (c / 5) ^ 2 ≤ (u - v) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hprod : c ^ 2 / 50 ≤ (u' - v') * (2 * (u - v) - (u' - v')) := by nlinarith
  have hw : δ / 2 ≤ a * b / (a + b) := by
    rw [le_div_iff₀ (add_pos ha0 hb0)]
    nlinarith [mul_le_mul_of_nonneg_right ha hb0.le, mul_le_mul_of_nonneg_right hb ha0.le]
  calc δ * c ^ 2 / 100 = δ / 2 * (c ^ 2 / 50) := by ring
    _ ≤ _ := mul_le_mul hw hprod (by positivity) ((by positivity : (0:ℝ) ≤ δ / 2).trans hw)

theorem TailShape.right_mass {x₁ : ℝ} (h : TailShape f x₁) (hf : SquareDensity f) (hx : 0 < x)
    (hx₁ : x₁ ≤ x) (hr : 3 * x ≤ r) : mass f x r ≤ 4 / 5 * f x * (r - x) := by
  have h1 : mass f x (2 * x) ≤ f x * (2 * x - x) := mass_le_of_le hf.integrable (by linarith)
    fun t ht => h.anti hx (hx.trans_le ht.1) ht.1
  have h2 : mass f (2 * x) r ≤ f (2 * x) * (r - 2 * x) := mass_le_of_le hf.integrable (by linarith)
    fun t ht => h.anti (by simpa using hx) (show (0:ℝ) < t by linarith [ht.1]) ht.1
  have h3 := h.half x hx₁
  have h4 := hf.nonneg x
  rw [← hf.mass_split (show x ≤ 2 * x by linarith) (show 2 * x ≤ r by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ r - 2 * x by linarith),
    mul_nonneg h4 (show 0 ≤ r - 3 * x by linarith)]

theorem TailShape.left_mass {x₁ : ℝ} (h : TailShape f x₁) (hf : SquareDensity f) (hl : 0 < l)
    (hlx : l ≤ x) : f x * (x - l) ≤ mass f l x :=
  le_mass_of_le hf.integrable hlx fun _ ht =>
    h.anti (hl.trans_le ht.1) (hl.trans_le hlx) ht.2.le

theorem sampleMass_nonneg (X : Fin n → ℝ) (l r : ℝ) : 0 ≤ sampleMass X l r := by
  rw [sampleMass_card]; positivity

theorem sampleMass_le_one (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r ≤ 1 := by
  rw [sampleMass_card]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem binValue_ge (hf : SquareDensity f) (X : Fin n → ℝ) (hlr : l < r) :
    -1 / (r - l) ≤ binValue f X l r := by
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hlr).le
  change -1 ≤ _ - 2 * _ * mass f l r
  have := hf.mass_nonneg l r
  have := hf.mass_le_one l r
  nlinarith [sq_nonneg (sampleMass X l r - mass f l r)]

theorem binValue_le (hf : SquareDensity f) (X : Fin n → ℝ) (hlr : l < r) :
    binValue f X l r ≤ 1 / (r - l) := by
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hlr).le
  change _ - 2 * _ * mass f l r ≤ 1
  have := mul_nonneg (sampleMass_nonneg X l r) (hf.mass_nonneg l r)
  have := pow_le_one₀ (n := 2) (sampleMass_nonneg X l r) (sampleMass_le_one X l r)
  linarith

theorem binValue_accurate (hlr : l < r) (h0 : 0 ≤ m) (hm : m ≤ mass f l r)
    (h : |sampleMass X l r - mass f l r| ≤ mass f l r / 20) :
    binValue f X l r ≤ -(9 / 10 * m ^ 2) / (r - l) := by
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hlr).le
  change _ - 2 * _ * mass f l r ≤ _
  have h1 := pow_le_pow_left₀ h0 hm 2
  have h2 : (sampleMass X l r - mass f l r) ^ 2 ≤ (mass f l r / 20) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- **Long bins across [0,1).** If the empirical masses of the intervals [l,1), l ≤ 0,
are accurate, a nearly optimal bin that contains [0,1) cannot be long. No assumption on f to the
left of 0 is needed. -/
theorem LineNear.left_pos (h : LineNear f X τ B) (hf : SquareDensity f) (hm : m = mass f 0 1)
    (hm0 : 0 < m) (hτ : τ ≤ m ^ 4 / 20)
    (hacc : ∀ l ≤ 0, |sampleMass X l 1 - mass f l 1| ≤ mass f l 1 / 20)
    (he : (l, r) ∈ B) (hr : 1 + 20 / m ^ 4 ≤ r) : 0 < l := by
  by_contra! hl
  have hm1 : m ≤ 1 := hm ▸ hf.mass_le_one 0 1
  have hm4 : 0 < m ^ 4 := by positivity
  have hm2 : 0 < m ^ 2 := by positivity
  have h42 : m ^ 4 ≤ m ^ 2 := pow_le_pow_of_le_one hm0.le hm1 (by norm_num)
  have h21 : m ^ 2 ≤ 1 := pow_le_one₀ hm0.le hm1
  have h20 : 0 < 20 / m ^ 4 := by positivity
  have hr1 : 1 < r := by linarith
  have inv {w : ℝ} (hw : 20 / m ^ 4 ≤ w) : 1 / w ≤ m ^ 4 / 20 := by
    have hw0 := h20.trans_le hw
    rw [div_le_iff₀ (by positivity)] at hw
    rw [div_le_div_iff₀ hw0 (by norm_num)]
    linarith
  have v1 := binValue_ge hf X (show l < r by linarith)
  have v2 := binValue_le hf X hr1
  have i1 := inv (show 20 / m ^ 4 ≤ r - l by linarith)
  have i2 := inv (show 20 / m ^ 4 ≤ r - 1 by linarith)
  have v1' : -(m ^ 4 / 20) ≤ binValue f X l r := by
    refine le_trans ?_ v1; rw [neg_div]; linarith
  have g1 := h.split_le hf.integrable hf.sq he (show l < 1 by linarith) hr1
  by_cases hM : -l ≤ 4 / m ^ 2
  · have v3 := binValue_accurate (X := X) (show l < 1 by linarith) hm0.le
      (hm ▸ hf.mass_mono hl le_rfl) (hacc l hl)
    have : -(9 / 10 * m ^ 2) / (1 - l) ≤ -(9 / 50 * m ^ 4) := by
      rw [div_le_iff₀ (by linarith)]
      have : m ^ 2 * (1 - l) ≤ 5 := by
        rw [le_div_iff₀ hm2] at hM
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hm2.le]
    linarith
  · push Not at hM
    have hl0 : l < 0 := by
      have : 0 < 4 / m ^ 2 := by positivity
      linarith
    have h' := h.1.split he (show l < 1 by linarith) hr1
    have hmem : (l, (1:ℝ)) ∈ splitBin B l 1 r := by simp [splitBin]
    have g2 := h'.split_loss hf.integrable hf.sq hmem hl0 zero_lt_one
    have g0 := h.1.split_loss hf.integrable hf.sq he (show l < 1 by linarith) hr1
    have g3 := h.2 _ (h'.split hmem hl0 zero_lt_one)
    have v3 := binValue_accurate (X := X) zero_lt_one hm0.le hm.le (hacc 0 le_rfl)
    have v4 := binValue_le hf X hl0
    have : 1 / (0 - l) ≤ m ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [div_lt_iff₀ hm2] at hM
      linarith
    norm_num at v3
    linarith

/-- **Forcing.** Let x be an accurate centre with n(F(3x)-F(x)) < K. Then no fit within the
explicit tolerance has a bin whose parts on both sides of x have expected count at least K.
Equivalently every bin containing x has a knot within K of x, in the scale nF. -/
theorem LineNear.no_straddle {x₁ : ℝ} (h : LineNear f X τ B) (hf : SquareDensity f)
    (hs : TailShape f x₁) (hn : 0 < n) (hK : 0 < K) (hm : m = mass f 0 1) (hm0 : 0 < m)
    (hacc : ∀ l ≤ 0, |sampleMass X l 1 - mass f l 1| ≤ mass f l 1 / 20)
    (hx₁ : x₁ ≤ x) (hx : 1 + 20 / m ^ 4 ≤ x) (hg : Accurate f X K x)
    (h3 : n * mass f x (3 * x) < K) (hτ : τ ≤ m ^ 4 / 20)
    (hτx : τ < min (x / 2) (K / (n * (f (x / 2) + 1))) * f x ^ 2 / 100)
    (he : (l, r) ∈ B) (hlx : l < x) (hxr : x < r)
    (ha : K ≤ n * mass f l x) (hb : K ≤ n * mass f x r) : False := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := by
    have : 0 < 20 / m ^ 4 := by positivity
    linarith
  have hl := h.left_pos hf hm hm0 hτ hacc he (hx.trans hxr.le)
  have hr : 3 * x ≤ r := by
    by_contra! hr
    exact (hb.trans (mul_le_mul_of_nonneg_left (hf.mass_mono le_rfl hr.le) hnR.le)).not_gt h3
  have hfx := hf.nonneg (x / 2)
  have hda : min (x / 2) (K / (n * (f (x / 2) + 1))) ≤ x - l := by
    rcases le_or_gt l (x / 2) with h' | h'
    · exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ?_
      have : mass f l x ≤ f (x / 2) * (x - l) := mass_le_of_le hf.integrable hlx.le fun t ht =>
        hs.anti (show (0:ℝ) < x / 2 by linarith) (hl.trans_le ht.1) (h'.le.trans ht.1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left this hnR.le, mul_pos hnR (sub_pos.mpr hlx)]
  have hdb : min (x / 2) (K / (n * (f (x / 2) + 1))) ≤ r - x :=
    (min_le_left _ _).trans (by linarith)
  have := gain_of_accurate X hf.integrable (hf.nonneg x) hlx hxr
    (lt_min (by linarith) (by positivity)) hda hdb (hs.left_mass hf hl hlx.le)
    (hs.right_mass hf hx0 hx₁ hr) (hf.mass_nonneg _ _) (hg.left l hlx ha) (hg.right r hxr hb)
  exact (hτx.trans_le (this.trans (h.split_le hf.integrable hf.sq he hlx hxr))).false

end OracleCount
