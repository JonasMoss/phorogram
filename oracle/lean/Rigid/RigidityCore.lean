module

public import Rigid.Interface

/-!
# Rigidity: the estimate

For one list let `H` be the height, `A` the curve with `A' = H` that has the value `count / n` at the
knots, `E` the function `edge`, and `U = H G` with `G(x) = ∫ (mean - f)` from the left end of the bin.
Then `E = H² - 2 U'`, and `E' = 2 H f'` with `E` continuous. For two lists with `|A₁ - A₂| ≤ C` this
gives `|K (A₁ - A₂) - U₁ + U₂| ≤ 6 C T + 2 C I`, where `K` is the mean height, `T` bounds the variation
of the heights, and `I` is the integral in `Rigidity`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

/-- What the estimate needs from one list. -/
structure Profile (f' : ℝ → ℝ) (a b K T : ℝ) (H A E U : ℝ → ℝ) : Prop where
  contA : ContinuousOn A (Icc a b)
  contE : ContinuousOn E (Icc a b)
  contU : ContinuousOn U (Icc a b)
  derA : ∀ x ∈ Ioo a b, HasDerivWithinAt A (H x) (Ioi x) x
  derE : ∀ x ∈ Ioo a b, HasDerivWithinAt E (2 * H x * f' x) (Ioi x) x
  derU : ∀ x ∈ Ioo a b, HasDerivWithinAt U ((H x ^ 2 - E x) / 2) (Ioi x) x
  mul : ∀ g, IntervalIntegrable g volume a b → IntervalIntegrable (fun x => g x * H x) volume a b
  near : ∀ x ∈ Icc a b, |H x - K| ≤ 2 * T
  parts : ∀ (D D' : ℝ → ℝ) (C t : ℝ), ContinuousOn D (Icc a b) →
    (∀ x ∈ Ioo a b, HasDerivWithinAt D (D' x) (Ioi x) x) → IntervalIntegrable D' volume a b →
    (∀ x ∈ Icc a b, |D x| ≤ C) → t ∈ Icc a b →
    |(∫ x in a..t, D' x * H x) - (D t * H t - D a * H a)| ≤ C * T
  startU : U a = 0
  endU : U b = 0

variable {f' f'' : ℝ → ℝ} {a b e K T C : ℝ} {H A E U H₁ A₁ E₁ U₁ H₂ A₂ E₂ U₂ : ℝ → ℝ}

theorem Profile.int (h : Profile f' a b K T H A E U) : IntervalIntegrable H volume a b := by
  simpa using h.mul (fun _ => 1) intervalIntegrable_const

/-- `∫ D' H` is `K D` up to a small error. -/
theorem Profile.parts' (h : Profile f' a b K T H A E U) {D D' : ℝ → ℝ} {t : ℝ}
    (hD : ContinuousOn D (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt D (D' x) (Ioi x) x)
    (hi : IntervalIntegrable D' volume a b) (hb : ∀ x ∈ Icc a b, |D x| ≤ C) (ht : t ∈ Icc a b)
    (h0 : D a = 0) : |(∫ x in a..t, D' x * H x) - K * D t| ≤ 3 * (C * T) := by
  have h1 := h.parts D D' C t hD hd hi hb ht
  have h2 := mul_le_mul (hb t ht) (h.near t ht) (abs_nonneg _) ((abs_nonneg _).trans (hb t ht))
  rw [← abs_mul] at h2
  rw [show (∫ x in a..t, D' x * H x) - K * D t = ((∫ x in a..t, D' x * H x) -
    (D t * H t - D a * H a)) + D t * (H t - K) by rw [h0]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- The difference of the edges varies little. -/
theorem edge_near (h₁ : Profile f' a b K T H₁ A₁ E₁ U₁) (h₂ : Profile f' a b K T H₂ A₂ E₂ U₂)
    (he : e = a ∨ e = b) (hab : a < b) (hd : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f' (Icc a b)) (hc' : ContinuousOn f'' (Icc a b)) (ha : A₁ a - A₂ a = 0)
    (hb : A₁ b - A₂ b = 0) (hC : ∀ x ∈ Icc a b, |A₁ x - A₂ x| ≤ C) {x : ℝ} (hx : x ∈ Icc a b) :
    |(E₁ x - E₂ x) - (E₁ e - E₂ e)| ≤ 2 * C * (|f' x| + abs (∫ t in e..x, |f'' t|)) := by
  have hm : e ∈ Icc a b := by rcases he with rfl | rfl <;> simp [hab.le]
  have h0 : A₁ e - A₂ e = 0 := by rcases he with rfl | rfl <;> assumption
  have sub : uIcc e x ⊆ Icc a b := uIcc_subset_Icc hm hx
  have cD : ContinuousOn (fun x => A₁ x - A₂ x) (Icc a b) := h₁.contA.sub h₂.contA
  have ci : ContinuousOn (fun y => -2 * (f'' y * (A₁ y - A₂ y))) (uIcc e x) :=
    (continuousOn_const.mul (hc'.mul cD)).mono sub
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := e) (b := x)
    (f := fun y => (E₁ y - E₂ y) - 2 * (f' y * (A₁ y - A₂ y)))
    (f' := fun y => -2 * (f'' y * (A₁ y - A₂ y)))
    (((h₁.contE.sub h₂.contE).sub (continuousOn_const.mul (hc.mul cD))).mono sub)
    (fun y hy => by
      have hy : y ∈ Ioo a b := ⟨(le_min hm.1 hx.1).trans_lt hy.1, hy.2.trans_le (max_le hm.2 hx.2)⟩
      refine (((h₁.derE y hy).sub (h₂.derE y hy)).sub (((hd y hy).hasDerivWithinAt.mul
        ((h₁.derA y hy).sub (h₂.derA y hy))).const_mul 2)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring) ci.intervalIntegrable
  simp only [h0, mul_zero, sub_zero] at key
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
  have b1 : |∫ y in e..x, -2 * (f'' y * (A₁ y - A₂ y))| ≤ abs (∫ y in e..x, 2 * C * |f'' y|) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ?_
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun y hy => ?_)
      have := mul_le_mul_of_nonneg_left (hC y (sub (uIoc_subset_uIcc hy))) (abs_nonneg (f'' y))
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      norm_num
      linarith
    · exact (continuousOn_const.mul (hc'.mono sub).abs).intervalIntegrable
  rw [key, intervalIntegral.integral_const_mul, abs_mul (2 * C),
    abs_of_nonneg (by positivity : 0 ≤ 2 * C)] at b1
  have b2 := mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg (f' x))
  rw [← abs_mul] at b2
  rw [show (E₁ x - E₂ x) - (E₁ e - E₂ e) = (E₁ x - E₂ x - 2 * (f' x * (A₁ x - A₂ x)) -
    (E₁ e - E₂ e)) + 2 * (f' x * (A₁ x - A₂ x)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul 2, abs_two]
  linarith

/-- The integral of the difference of the edges. -/
theorem edge_integral (h₁ : Profile f' a b K T H₁ A₁ E₁ U₁) (h₂ : Profile f' a b K T H₂ A₂ E₂ U₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ x in a..t, (E₁ x - E₂ x) = (∫ x in a..t, (H₁ x - H₂ x) * H₁ x) +
      (∫ x in a..t, (H₁ x - H₂ x) * H₂ x) - 2 * U₁ t + 2 * U₂ t := by
  have sub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2
  have one {H A E U : ℝ → ℝ} (h : Profile f' a b K T H A E U) :
      IntervalIntegrable (fun x => (H x ^ 2 - E x) / 2) volume a t ∧
        ∫ x in a..t, (H x ^ 2 - E x) / 2 = U t := by
    have i : IntervalIntegrable (fun x => (H x ^ 2 - E x) / 2) volume a t := by
      have i1 := h.mul H h.int
      have i2 : IntervalIntegrable E volume a b :=
        (h.contE.mono (by rw [uIcc_of_le (ht.1.trans ht.2)])).intervalIntegrable
      simpa only [sq] using ((i1.sub i2).div_const 2).mono_set sub
    refine ⟨i, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (h.contU.mono (Icc_subset_Icc_right ht.2))
      (fun x hx => h.derU x ⟨hx.1, hx.2.trans_le ht.2⟩) i, h.startU, sub_zero]
  obtain ⟨i1, e1⟩ := one h₁
  obtain ⟨i2, e2⟩ := one h₂
  have hi := h₁.int.sub h₂.int
  have j1 := (h₁.mul _ hi).mono_set sub
  have j2 := (h₂.mul _ hi).mono_set sub
  rw [← e1, ← e2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_sub (j1.add j2)
    (i1.const_mul 2), ← intervalIntegral.integral_add ((j1.add j2).sub (i1.const_mul 2))
    (i2.const_mul 2)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

theorem core (h₁ : Profile f' a b K T H₁ A₁ E₁ U₁) (h₂ : Profile f' a b K T H₂ A₂ E₂ U₂)
    (he : e = a ∨ e = b) (hab : a < b) (hd : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f' (Icc a b)) (hc' : ContinuousOn f'' (Icc a b)) (ha : A₁ a - A₂ a = 0)
    (hb : A₁ b - A₂ b = 0) (hC : ∀ x ∈ Icc a b, |A₁ x - A₂ x| ≤ C) {t : ℝ} (ht : t ∈ Icc a b) :
    |2 * K * (A₁ t - A₂ t) - 2 * U₁ t + 2 * U₂ t| ≤
      12 * (C * T) + 4 * (C * ∫ x in a..b, (|f' x| + abs (∫ t in e..x, |f'' t|))) := by
  set J : ℝ → ℝ := fun x => |f' x| + abs (∫ t in e..x, |f'' t|) with hJ
  have hm : e ∈ Icc a b := by rcases he with rfl | rfl <;> simp [hab.le]
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC a ⟨le_rfl, hab.le⟩)
  have cJ : ContinuousOn J (Icc a b) := by
    refine hc.abs.add (ContinuousOn.abs ?_)
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := e) (b₁ := a)
      (b₂ := b) (f := fun t => |f'' t|)
      (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab.le]; exact hc'.abs)
      (by rwa [uIcc_of_le hab.le])
    rwa [uIcc_of_le hab.le] at this
  have cP : ContinuousOn (fun x => E₁ x - E₂ x) (Icc a b) := h₁.contE.sub h₂.contE
  set p₀ := E₁ e - E₂ e
  set I := ∫ x in a..b, J x
  -- the integral of the difference of the edges up to `s`
  have s1 {s : ℝ} (hs : s ∈ Icc a b) :
      |(∫ x in a..s, (E₁ x - E₂ x)) - (s - a) * p₀| ≤ 2 * C * I := by
    have m : uIcc a s ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hs
    have e1 : (∫ x in a..s, (E₁ x - E₂ x)) - (s - a) * p₀ =
        ∫ x in a..s, ((E₁ x - E₂ x) - p₀) := by
      rw [intervalIntegral.integral_sub (cP.mono m).intervalIntegrable (by simp)]; simp
    have i1 : IntervalIntegrable (fun x => 2 * C * J x) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab.le]
      exact continuousOn_const.mul cJ
    rw [e1, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun x hx => ?_)
      (i1.mono_set (by rwa [uIcc_of_le hab.le]))).trans ?_
    · exact edge_near h₁ h₂ he hab hd hc hc' ha hb hC (m (by
        rw [uIcc_of_le hs.1]; exact Ioc_subset_Icc_self hx))
    · refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (.of_forall fun x => ?_) i1
      exact mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  -- its value
  have cD : ContinuousOn (fun x => A₁ x - A₂ x) (Icc a b) := h₁.contA.sub h₂.contA
  have s2 {s : ℝ} (hs : s ∈ Icc a b) : |(∫ x in a..s, (E₁ x - E₂ x)) -
      (2 * K * (A₁ s - A₂ s) - 2 * U₁ s + 2 * U₂ s)| ≤ 6 * (C * T) := by
    have q1 := h₁.parts' cD (fun x hx => (h₁.derA x hx).sub (h₂.derA x hx)) (h₁.int.sub h₂.int)
      hC hs ha
    have q2 := h₂.parts' cD (fun x hx => (h₁.derA x hx).sub (h₂.derA x hx)) (h₁.int.sub h₂.int)
      hC hs ha
    rw [edge_integral h₁ h₂ hs]
    rw [abs_le] at q1 q2 ⊢
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have b1 := s1 (s := b) ⟨hab.le, le_rfl⟩
  have b2 := s2 (s := b) ⟨hab.le, le_rfl⟩
  rw [hb, h₁.endU, h₂.endU] at b2
  have b3 : |(b - a) * p₀| ≤ 6 * (C * T) + 2 * C * I := by
    rw [abs_le] at b1 b2 ⊢; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have b4 : |(t - a) * p₀| ≤ |(b - a) * p₀| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_pos (sub_pos.2 hab)]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _)
  have b5 := abs_le.1 (b4.trans b3)
  have b6 := abs_le.1 (s1 ht)
  have b7 := abs_le.1 (s2 ht)
  rw [abs_le]
  constructor <;> linarith [b5.1, b5.2, b6.1, b6.2, b7.1, b7.2]

end Rigid
