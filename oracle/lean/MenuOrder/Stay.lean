import Mathlib

/-! # A walk that stays above zero

A walk starts at x and has independent steps with law ν and mean 0.

* `stay m x`: the probability that the walk is ≥ 0 at the times 0, …, m.
* `up m x`: the mean of the positive part at time m.
* `both m x`: the mean of the positive part at time m on the event that the walk stayed ≥ 0.

The two are positively correlated (`stay_mul_up`), and `both m x` is at most x plus the mean
overshoot (`both_le`). So `stay m x` is at most (x + overshoot)/`up m x` (`stay_bound`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

/-- Chebyshev's inequality for two monotone functions. -/
theorem mono_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] {F G : ℝ → ℝ} (hF : Monotone F)
    (hG : Monotone G) (iF : Integrable F ν) (iG : Integrable G ν)
    (iFG : Integrable (fun y => F y * G y) ν) :
    (∫ y, F y ∂ν) * ∫ y, G y ∂ν ≤ ∫ y, F y * G y ∂ν := by
  have h1 (a : ℝ) : F a * (∫ y, G y ∂ν) + G a * (∫ y, F y ∂ν) ≤
      F a * G a + ∫ y, F y * G y ∂ν := by
    have h2 : 0 ≤ ∫ y, (F a - F y) * (G a - G y) ∂ν := integral_nonneg fun y => by
      rcases le_total a y with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hF h)) (sub_nonpos.2 (hG h))
      · exact mul_nonneg (sub_nonneg.2 (hF h)) (sub_nonneg.2 (hG h))
    have h3 : ∫ y, (F a - F y) * (G a - G y) ∂ν = F a * G a + ∫ y, F y * G y ∂ν -
        (F a * (∫ y, G y ∂ν) + G a * (∫ y, F y ∂ν)) := by
      have e : (fun y => (F a - F y) * (G a - G y)) =
          fun y => (F a * G a + F y * G y) - (F a * G y + G a * F y) := by ext y; ring
      have i1 : Integrable (fun y => F a * G a + F y * G y) ν := (integrable_const _).add iFG
      have i2 : Integrable (fun y => F a * G y + G a * F y) ν :=
        (iG.const_mul _).add (iF.const_mul _)
      rw [e, integral_sub i1 i2, integral_add (integrable_const _) iFG, integral_add (iG.const_mul _) (iF.const_mul _)]
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  have h2 := integral_mono ((iF.mul_const (∫ y, G y ∂ν)).add (iG.mul_const (∫ y, F y ∂ν)))
    (iFG.add (integrable_const _)) h1
  simp only [Pi.add_apply] at h2
  rw [integral_add (iF.mul_const _) (iG.mul_const _), integral_add iFG (integrable_const _),
    integral_mul_const, integral_mul_const, integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  linarith

def stay (ν : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x then 1 else 0
  | m+1, x => if 0 ≤ x then ∫ y, stay ν m (x+y) ∂ν else 0

def up (ν : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | m+1, x => ∫ y, up ν m (x+y) ∂ν

def both (ν : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | m+1, x => if 0 ≤ x then ∫ y, both ν m (x+y) ∂ν else 0

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem mono_int {F : ℝ → ℝ} (hF : Monotone F) {K : ℝ} (hK : ∀ x, |F x| ≤ |x| + K)
    (hi : Integrable (fun y => y) ν) (x : ℝ) : Integrable (fun y => F (x+y)) ν := by
  have hm : Measurable fun y => F (x+y) := hF.measurable.comp (measurable_const_add x)
  refine Integrable.mono' ((hi.abs).add (integrable_const (|x|+K))) hm.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  have := hK (x+y)
  have := abs_add_le x y
  simp only [Pi.add_apply]; linarith

theorem step_mono {F : ℝ → ℝ} (hF : Monotone F) {K : ℝ} (hK : ∀ x, |F x| ≤ |x| + K)
    (hi : Integrable (fun y => y) ν) : Monotone fun x => ∫ y, F (x+y) ∂ν := fun x x' h =>
  integral_mono (mono_int hF hK hi x) (mono_int hF hK hi x') fun y => hF (by linarith)

theorem step_bound {F : ℝ → ℝ} (hF : Monotone F) {K : ℝ} (hK : ∀ x, |F x| ≤ |x| + K)
    (hi : Integrable (fun y => y) ν) (x : ℝ) :
    |∫ y, F (x+y) ∂ν| ≤ |x| + (K + ∫ y, |y| ∂ν) := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (mono_int hF hK hi x).abs ((integrable_const (|x|+K)).add hi.abs)
    fun y => ?_).trans_eq ?_
  · have := hK (x+y)
    have := abs_add_le x y
    simp only [Pi.add_apply]; linarith
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi.abs]; simp; ring

theorem up_facts (hi : Integrable (fun y => y) ν) (m : ℕ) :
    Monotone (up ν m) ∧ (∀ x, 0 ≤ up ν m x) ∧ ∃ K, ∀ x, |up ν m x| ≤ |x| + K := by
  induction m with
  | zero => exact ⟨fun x y h => max_le_max_right 0 h, fun x => le_max_right _ _, 0, fun x => by
      simp only [up]; rw [abs_of_nonneg (le_max_right _ _), add_zero]
      exact max_le (le_abs_self x) (abs_nonneg x)⟩
  | succ m ih =>
    obtain ⟨h1, h2, K, h3⟩ := ih
    exact ⟨step_mono h1 h3 hi, fun x => integral_nonneg fun y => h2 _, _, step_bound h1 h3 hi⟩

theorem both_facts (hi : Integrable (fun y => y) ν) (m : ℕ) :
    Monotone (both ν m) ∧ (∀ x, 0 ≤ both ν m x) ∧ ∃ K, ∀ x, |both ν m x| ≤ |x| + K := by
  induction m with
  | zero => exact up_facts (ν := ν) hi 0
  | succ m ih =>
    obtain ⟨h1, h2, K, h3⟩ := ih
    have h4 (x : ℝ) : 0 ≤ ∫ y, both ν m (x+y) ∂ν := integral_nonneg fun y => h2 _
    have hK := h3 0
    have hK0 : 0 ≤ K := by have := abs_nonneg (both ν m 0); simp at hK; linarith
    refine ⟨fun x x' h => ?_, fun x => ?_, K + ∫ y, |y| ∂ν, fun x => ?_⟩
    · simp only [both]
      split_ifs with a b
      · exact step_mono h1 h3 hi h
      · linarith
      · exact h4 _
      · exact le_rfl
    · simp only [both]; split_ifs; exacts [h4 _, le_rfl]
    · simp only [both]; split_ifs
      · exact step_bound h1 h3 hi x
      · have : 0 ≤ ∫ y, |y| ∂ν := integral_nonneg fun y => abs_nonneg y
        rw [abs_zero]; positivity

theorem stay_facts (hi : Integrable (fun y => y) ν) (m : ℕ) :
    Monotone (stay ν m) ∧ (∀ x, 0 ≤ stay ν m x) ∧ ∀ x, stay ν m x ≤ 1 := by
  induction m with
  | zero =>
    refine ⟨fun x x' h => ?_, fun x => ?_, fun x => ?_⟩ <;> simp only [stay] <;> split_ifs <;>
      linarith
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hK (x : ℝ) : |stay ν m x| ≤ |x| + 1 := by
      rw [abs_of_nonneg (h2 x)]; linarith [h3 x, abs_nonneg x]
    have h4 (x : ℝ) : 0 ≤ ∫ y, stay ν m (x+y) ∂ν := integral_nonneg fun y => h2 _
    refine ⟨fun x x' h => ?_, fun x => ?_, fun x => ?_⟩
    · simp only [stay]
      split_ifs with a b
      · exact step_mono h1 hK hi h
      · linarith
      · exact h4 _
      · exact le_rfl
    · simp only [stay]; split_ifs; exacts [h4 _, le_rfl]
    · simp only [stay]; split_ifs
      · refine (integral_mono (mono_int h1 hK hi x) (integrable_const 1) fun y => h3 _).trans ?_
        simp
      · exact zero_le_one

/-- Staying above zero and being high at the end are positively correlated. -/
theorem stay_mul_up (hi : Integrable (fun y => y) ν) (m : ℕ) (x : ℝ) :
    stay ν m x * up ν m x ≤ both ν m x := by
  induction m generalizing x with
  | zero =>
    simp only [stay, up, both]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]; exact le_max_right _ _
  | succ m ih =>
    simp only [stay, up, both]
    split_ifs with h
    · obtain ⟨s1, s2, s3⟩ := stay_facts (ν := ν) hi m
      obtain ⟨u1, u2, K, u3⟩ := up_facts (ν := ν) hi m
      obtain ⟨b1, b2, K', b3⟩ := both_facts (ν := ν) hi m
      have hs := mono_int (ν := ν) s1 (K := 1) (fun x => by
        rw [abs_of_nonneg (s2 x)]; linarith [s3 x, abs_nonneg x]) hi x
      have hu := mono_int (ν := ν) u1 u3 hi x
      have hsu : Integrable (fun y => stay ν m (x+y) * up ν m (x+y)) ν :=
        Integrable.mono' (mono_int (ν := ν) b1 b3 hi x)
          (hs.aestronglyMeasurable.mul hu.aestronglyMeasurable) (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (s2 _) (u2 _))]; exact ih _)
      exact (mono_mul (fun a b h => s1 (by linarith)) (fun a b h => u1 (by linarith)) hs hu
        hsu).trans (integral_mono hsu (mono_int (ν := ν) b1 b3 hi x) fun y => ih _)
    · rw [zero_mul]

/-- The mean height on the event of staying above zero. The hypothesis bounds the overshoot of one
step below zero, where o counts once and δ at every step. -/
theorem both_le (hi : Integrable (fun y => y) ν) (h0 : ∫ y, y ∂ν = 0) {o δ : ℝ}
    (hδ : 0 ≤ δ) (hov : ∀ x, 0 ≤ x → ∫ y, max (-(x+y)) 0 ∂ν ≤
      o * (∫ y, (if 0 ≤ x+y then (0:ℝ) else 1) ∂ν) + δ) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    both ν m x ≤ x + o * (1 - stay ν m x) + m*δ := by
  induction m generalizing x with
  | zero => simp [both, stay, hx]
  | succ m ih =>
    obtain ⟨s1, s2, s3⟩ := stay_facts (ν := ν) hi m
    obtain ⟨b1, b2, K', b3⟩ := both_facts (ν := ν) hi m
    have hs := mono_int (ν := ν) s1 (K := 1) (fun x => by
        rw [abs_of_nonneg (s2 x)]; linarith [s3 x, abs_nonneg x]) hi x
    have hb := mono_int (ν := ν) b1 b3 hi x
    simp only [both, stay, ite_eq_left hx]
    have hind : Integrable (fun y => if 0 ≤ x+y then (0:ℝ) else 1) ν := by
      refine Integrable.mono' (integrable_const 1) ?_ (ae_of_all _ fun y => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const (measurable_const_add x))
          measurable_const measurable_const).aestronglyMeasurable
      · split_ifs <;> simp
    have hneg : Integrable (fun y => max (-(x+y)) 0) ν := by
      exact ((integrable_const x).add hi).neg.pos_part
    have key (y : ℝ) : both ν m (x+y) ≤ (x + y) + max (-(x+y)) 0 + (o * (1 - stay ν m (x+y)) -
        o * (if 0 ≤ x+y then (0:ℝ) else 1)) + m*δ := by
      by_cases h : 0 ≤ x+y
      · have := ih h
        rw [ite_eq_left h, max_eq_right (by linarith)]; linarith
      · have h1 : both ν m (x+y) = 0 := by
          cases m <;> simp [both, h]; linarith
        have h2 : stay ν m (x+y) = 0 := by cases m <;> simp [stay, h]
        rw [h1, h2, ite_eq_right h, max_eq_left (by linarith)]
        have : 0 ≤ (m:ℝ)*δ := by positivity
        linarith
    have e1 : Integrable (fun y => (x + y) + max (-(x+y)) 0) ν :=
      ((integrable_const x).add hi).add hneg
    have e2 : Integrable (fun y => o * (1 - stay ν m (x+y)) -
        o * (if 0 ≤ x+y then (0:ℝ) else 1)) ν :=
      (((integrable_const _).sub hs).const_mul _).sub (hind.const_mul _)
    have e0 : Integrable (fun y => x + y) ν := (integrable_const x).add hi
    have e3 : Integrable (fun y => (x + y) + max (-(x+y)) 0 + (o * (1 - stay ν m (x+y)) -
        o * (if 0 ≤ x+y then (0:ℝ) else 1))) ν := e1.add e2
    refine (integral_mono hb (e3.add (integrable_const (m*δ))) key).trans ?_
    have e4 := integral_add e3 (integrable_const ((m:ℝ)*δ))
    refine e4.trans_le ?_
    have e5 : Integrable (fun y => o * (1 - stay ν m (x+y))) ν :=
      ((integrable_const _).sub hs).const_mul _
    rw [integral_add e1 e2, integral_add e0 hneg,
      integral_add (integrable_const x) hi, h0, integral_sub e5
      (hind.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (integrable_const _) hs]
    have := hov x hx
    simp only [integral_const, probReal_univ, one_smul]
    push_cast; linarith

/-- **The chance of staying above zero.** -/
theorem stay_bound (hi : Integrable (fun y => y) ν) (h0 : ∫ y, y ∂ν = 0) {o δ : ℝ} (ho : 0 ≤ o)
    (hδ : 0 ≤ δ) (hov : ∀ x, 0 ≤ x → ∫ y, max (-(x+y)) 0 ∂ν ≤
      o * (∫ y, (if 0 ≤ x+y then (0:ℝ) else 1) ∂ν) + δ) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stay ν m x * up ν m 0 ≤ x + o + m*δ := by
  have h1 := (up_facts (ν := ν) hi m).1 hx
  have h2 := stay_mul_up (ν := ν) hi m x
  have h3 := both_le hi h0 hδ hov m hx
  have h4 := (stay_facts (ν := ν) hi m).2.1 x
  have h5 := mul_le_mul_of_nonneg_left h1 h4
  have h6 := mul_nonneg ho h4
  linarith

end OracleCount.MenuOrder
