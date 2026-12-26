module

public import JumpRisk.Tree.Basic

/-! # Cutting where the variation is large

U is nondecreasing and bounds the increments of f, for example the variation of f on [0,x]. An
interval of length w with increment V of U is cut into halves as long as w V² > e₀. With constants
on the pieces each piece has error at most e₀, and there are at most 1 + 4 V √(w/e₀) pieces.
With s full rounds of cuts first, there are at most 2^s + 4 V √(w/(2^s e₀)).

The function g equals f almost everywhere on (0,1]. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {f g U : ℝ → ℝ} {a w δ c s e₀ : ℝ}

/-- U controls the increments of f on [0,1]. -/
def Ctrl (f U : ℝ → ℝ) : Prop := ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ U y - U x

theorem Ctrl.mono (h : Ctrl f U) {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ 1) : U x ≤ U y :=
  sub_nonneg.mp ((abs_nonneg _).trans (h x y h0 h1 h2))

theorem good_leaf (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (h1 : a + w ≤ 1) (h : ∀ x ∈ Ioc a (a+w), |c + s * (x - (a + w/2)) - f x| ≤ δ) :
    Good g .leaf a w (w * δ ^ 2) := by
  refine ⟨c, s, (le_abs_self _).trans ?_⟩
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := a + w)
    (C := δ ^ 2) (f := fun x => (c + s * (x - (a + w/2)) - g x) ^ 2) (by
      filter_upwards [hg] with x hx hm
      rw [uIoc_of_le (by linarith)] at hm
      rw [hx ⟨ha.trans_lt hm.1, hm.2.trans h1⟩, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x hm) 2)
  refine h2.trans_eq ?_
  rw [add_sub_cancel_left, abs_of_nonneg hw, mul_comm]

/-- The constant f a on an interval with little variation. -/
theorem Ctrl.good_const (h : Ctrl f U) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) (ha : 0 ≤ a)
    (hw : 0 ≤ w) (h1 : a + w ≤ 1) : Good g .leaf a w (w * (U (a+w) - U a) ^ 2) := by
  refine good_leaf (c := f a) (s := 0) hg ha hw h1 fun x hx => ?_
  rw [zero_mul, add_zero, abs_sub_comm]
  refine (h a x ha hx.1.le (hx.2.trans h1)).trans ?_
  linarith [h.mono (ha.trans hx.1.le) hx.2 h1]

theorem Ctrl.halves (h : Ctrl f U) (ha : 0 ≤ a) (hw : 0 ≤ w) (h1 : a + w ≤ 1) :
    0 ≤ U (a + w/2) - U a ∧ 0 ≤ U (a + w/2 + w/2) - U (a + w/2) ∧
      U (a + w/2 + w/2) = U (a + w) :=
  ⟨sub_nonneg.mpr (h.mono ha (by linarith) (by linarith)),
    sub_nonneg.mpr (h.mono (by linarith) (by linarith) (by linarith)),
    congrArg U (by ring)⟩

/-- **Cutting by variation.** The bound on the pieces is linear in the variation. -/
theorem cut_exists (h : Ctrl f U) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) (he : 0 < e₀) (d : ℕ) :
    ∀ a w : ℝ, 0 ≤ a → 0 < w → a + w ≤ 1 → w * (U (a+w) - U a) ^ 2 ≤ 2 ^ d * e₀ →
    ∃ T : Tree, (T.leaves : ℝ) ≤ 1 + 4 * (U (a+w) - U a) * √(w / e₀) ∧
      Good g T a w (e₀ * T.leaves) := by
  have base : ∀ a w : ℝ, 0 ≤ a → 0 < w → a + w ≤ 1 → w * (U (a+w) - U a) ^ 2 ≤ e₀ →
      ∃ T : Tree, (T.leaves : ℝ) ≤ 1 + 4 * (U (a+w) - U a) * √(w / e₀) ∧
        Good g T a w (e₀ * T.leaves) := fun a w ha hw h1 hd => by
    have := sub_nonneg.mpr (h.mono ha (by linarith : a ≤ a + w) h1)
    refine ⟨.leaf, ?_, (h.good_const hg ha hw.le h1).mono (by simpa [Tree.leaves] using hd)⟩
    simp only [Tree.leaves, Nat.cast_one]
    linarith [mul_nonneg (mul_nonneg zero_le_four this) (Real.sqrt_nonneg (w / e₀))]
  induction d with
  | zero => intro a w ha hw h1 hd; exact base a w ha hw h1 (by simpa using hd)
  | succ d ih =>
    intro a w ha hw h1 hd
    rcases le_or_gt (w * (U (a+w) - U a) ^ 2) e₀ with h2 | h2
    · exact base a w ha hw h1 h2
    obtain ⟨v1, v2, e⟩ := h.halves ha hw.le h1
    have key : ∀ v, 0 ≤ v → v ≤ U (a+w) - U a → w/2 * v ^ 2 ≤ 2 ^ d * e₀ := fun v hv hv' => by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' 2) (half_pos hw).le
      rw [pow_succ (2:ℝ) d] at hd
      linarith
    obtain ⟨l, l1, l2⟩ := ih a (w/2) ha (half_pos hw) (by linarith) (key _ v1 (by linarith))
    obtain ⟨r, r1, r2⟩ := ih (a + w/2) (w/2) (by linarith) (half_pos hw) (by linarith)
      (key _ v2 (by linarith))
    refine ⟨.node l r, ?_, _, _, ?_, l2, r2⟩
    · set V := U (a+w) - U a
      have hV : 0 ≤ V := by linarith
      set ρ := √(w / e₀) with hρ
      have hs : √(w/2 / e₀) ≤ 3/4 * ρ := by
        rw [hρ, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have : 0 < w / e₀ := by positivity
        rw [show w/2/e₀ = w/e₀/2 by ring]; linarith
      have hp : 1 ≤ V * ρ := by
        have h3 : 1 ≤ (V * ρ) ^ 2 := by
          rw [mul_pow, hρ, Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ he]
          linarith
        nlinarith [mul_nonneg hV (Real.sqrt_nonneg (w / e₀))]
      have hs' := mul_le_mul_of_nonneg_left hs hV
      have e2 : V = (U (a + w/2) - U a) + (U (a + w/2 + w/2) - U (a + w/2)) := by rw [e]; ring
      have e3 : V * √(w/2 / e₀) = (U (a + w/2) - U a) * √(w/2 / e₀) +
        (U (a + w/2 + w/2) - U (a + w/2)) * √(w/2 / e₀) := by rw [← add_mul, ← e2]
      simp only [Tree.leaves, Nat.cast_add]
      linarith
    · simp only [Tree.leaves, Nat.cast_add]; linarith

/-- **Cuts after s full rounds of halving.** -/
theorem rounds_exists (h : Ctrl f U) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) (he : 0 < e₀)
    (s : ℕ) : ∀ a w : ℝ, 0 ≤ a → 0 < w → a + w ≤ 1 →
    ∃ T : Tree, (T.leaves : ℝ) ≤ 2 ^ s + 4 * (U (a+w) - U a) * √(w / 2 ^ s / e₀) ∧
      Good g T a w (e₀ * T.leaves) := by
  induction s with
  | zero =>
    intro a w ha hw h1
    obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (w * (U (a+w) - U a) ^ 2 / e₀) one_lt_two
    simpa using cut_exists h hg he d a w ha hw h1 ((div_lt_iff₀ he).mp hd).le
  | succ s ih =>
    intro a w ha hw h1
    obtain ⟨v1, v2, e⟩ := h.halves ha hw.le h1
    obtain ⟨l, l1, l2⟩ := ih a (w/2) ha (half_pos hw) (by linarith)
    obtain ⟨r, r1, r2⟩ := ih (a + w/2) (w/2) (by linarith) (half_pos hw) (by linarith)
    refine ⟨.node l r, ?_, _, _, ?_, l2, r2⟩
    · rw [e] at r1
      rw [show w / 2 ^ (s+1) = w/2 / 2 ^ s by rw [pow_succ']; field_simp, pow_succ']
      simp only [Tree.leaves, Nat.cast_add]
      linarith
    · simp only [Tree.leaves, Nat.cast_add]; linarith

end OracleCount.JumpRisk
