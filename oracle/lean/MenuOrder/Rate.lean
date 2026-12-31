import MenuOrder.Tilt
import Count.Moments
import Count.TubeMass

/-! # Poisson walks that stay above zero

The steps are s(N - a) with N Poisson of mean a. After m steps with ma large, the chance to have
stayed above zero from height x is at most a constant times the height plus one overshoot, divided
by the scale |s|√(ma) of the walk. Upward jumps overshoot by at most a|s| (`stay_right`), downward
jumps by |s| and a term that is small for fine cells (`stay_left`). -/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.MenuOrder

/-- The law of one step. -/
def stepLaw (s : ℝ) (a : ℝ≥0) : Measure ℝ := (poissonMeasure a).map fun k : ℕ => s*((k:ℝ)-a)

instance {s : ℝ} {a : ℝ≥0} : IsProbabilityMeasure (stepLaw s a) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

theorem step_int (s : ℝ) (a : ℝ≥0) :
    Integrable (fun k : ℕ => s*((k:ℝ)-a)) (poissonMeasure a) :=
  (poisson_centered a).1.const_mul s

theorem stepLaw_int (s : ℝ) (a : ℝ≥0) : Integrable (fun y => y) (stepLaw s a) :=
  (integrable_map_measure aestronglyMeasurable_id (Measurable.of_discrete).aemeasurable).2
    (step_int s a)

theorem stepLaw_integral (s : ℝ) (a : ℝ≥0) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ y, F y ∂stepLaw s a = ∫ k : ℕ, F (s*((k:ℝ)-a)) ∂poissonMeasure a :=
  integral_map (Measurable.of_discrete).aemeasurable hF.aestronglyMeasurable

theorem stepLaw_mean (s : ℝ) (a : ℝ≥0) : ∫ y, y ∂stepLaw s a = 0 := by
  rw [stepLaw_integral s a measurable_id', integral_const_mul, (poisson_centered a).2.2.1, mul_zero]

theorem pos_int (s x : ℝ) (a : ℝ≥0) :
    Integrable (fun k : ℕ => max (x + s*((k:ℝ)-a)) 0) (poissonMeasure a) :=
  ((integrable_const x).add (step_int s a)).pos_part

theorem up_eq (s : ℝ) (a : ℝ≥0) (m : ℕ) (x : ℝ) : up (stepLaw s a) m x =
    ∫ k : ℕ, max (x + s*((k:ℝ)-(m*a:ℝ≥0))) 0 ∂poissonMeasure (m*a) := by
  induction m generalizing x with
  | zero =>
    have h : poissonMeasure 0 = Measure.dirac 0 := by
      refine Measure.ext_of_singleton fun k => ?_
      rw [poissonMeasure_singleton]
      cases k <;> simp
    simp [up, h]
  | succ m ih =>
    obtain ⟨u1, -, K, -⟩ := up_facts (stepLaw_int s a) m
    refine (stepLaw_integral s a (F := fun y => up (stepLaw s a) m (x+y))
      (u1.measurable.comp (measurable_const_add x))).trans ?_
    simp only [ih]
    have e : (((m+1:ℕ):ℝ≥0)*a) = a + m*a := by push_cast; ring
    rw [e, ← poissonMeasure_conv_poissonMeasure, integral_conv]
    · refine integral_congr_ae (ae_of_all _ fun j => integral_congr_ae (ae_of_all _ fun k => ?_))
      dsimp only; push_cast; congr 1; ring
    · have := pos_int s x (a + m*a)
      rw [← poissonMeasure_conv_poissonMeasure] at this
      exact this

/-- The walk is of order |s|√(ma) after m steps. -/
theorem up_large : ∃ c R : ℝ, 0 < c ∧ ∀ (s : ℝ) (a : ℝ≥0) (m : ℕ), R ≤ m*a →
    c * (|s| * √(m*a)) ≤ up (stepLaw s a) m 0 := by
  obtain ⟨c, hc, h⟩ := tube_mass (show (0:ℝ) < 2 by norm_num)
  obtain ⟨R, hR⟩ := h 1 one_pos le_rfl
  refine ⟨c, max R 1, hc, fun s a m hm => ?_⟩
  rw [up_eq]
  set r : ℝ≥0 := m*a
  have hr : ((m:ℝ)*a) = r := by simp [r]
  rw [hr] at hm ⊢
  have hr1 : (1:ℝ) ≤ r := (le_max_right _ _).trans hm
  have hs : 0 < √(r:ℝ) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨y, hy, hsy⟩ : ∃ y : ℝ, |y| ≤ 2 ∧ ∀ z, |z - y| ≤ 1 → |s| ≤ s*z := by
    rcases le_total 0 s with h0 | h0
    · refine ⟨2, by norm_num, fun z hz => ?_⟩
      have := (abs_le.1 hz).1
      rw [abs_of_nonneg h0]; nlinarith
    · refine ⟨-2, by norm_num, fun z hz => ?_⟩
      have := (abs_le.1 hz).2
      rw [abs_of_nonpos h0]; nlinarith
  have h1 := hR r y ((le_max_left _ _).trans hm) hy
  rw [mul_one] at h1
  set A := {k : ℕ | |((k:ℝ)-(r:ℝ))/√(r:ℝ) - y| ≤ 1}
  have h2 : ∫ k, A.indicator (fun _ => |s| * √(r:ℝ)) k ∂poissonMeasure r ≤
      ∫ k : ℕ, max (0 + s*((k:ℝ)-r)) 0 ∂poissonMeasure r := by
    refine integral_mono ((integrable_const _).indicator (.of_discrete)) (pos_int s 0 r) fun k => ?_
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      refine le_trans ?_ (le_max_left _ _)
      have := mul_le_mul_of_nonneg_right (hsy _ hk) hs.le
      have e : s*(((k:ℝ)-r)/√(r:ℝ))*√(r:ℝ) = s*((k:ℝ)-r) := by field_simp
      rw [e] at this; linarith
    · rw [indicator_of_notMem hk]; exact le_max_right _ _
  rw [integral_indicator_const _ (.of_discrete), smul_eq_mul] at h2
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem div_out {q s c K : ℝ} (hc : 0 < c) (hs : 0 < s) (h : q*s*c ≤ K) : q ≤ 1/c*K/s := by
  rw [le_div_iff₀ hs, one_div, inv_mul_eq_div, le_div_iff₀ hc]; exact h

theorem ind_int (s x : ℝ) (a : ℝ≥0) :
    Integrable (fun k : ℕ => if 0 ≤ x + s*((k:ℝ)-a) then (0:ℝ) else 1) (poissonMeasure a) :=
  Integrable.mono' (integrable_const 1) (Measurable.of_discrete).aestronglyMeasurable
    (ae_of_all _ fun k => by split_ifs <;> simp)

theorem stay_right : ∃ C R : ℝ, 0 < C ∧ ∀ (T : ℝ) (a : ℝ≥0) (m : ℕ) (x : ℝ), 0 < T → R ≤ m*a →
    0 ≤ x → stay (stepLaw (1/T) a) m x ≤ C * (T*x + a) / √(m*a) := by
  obtain ⟨c, R, hc, h⟩ := up_large
  refine ⟨1/c, max R 1, by positivity, fun T a m x hT hm hx => ?_⟩
  have hs : 0 < √((m:ℝ)*a) := Real.sqrt_pos.2 (by linarith [(le_max_right R 1).trans hm])
  have h1 := h (1/T) a m ((le_max_left _ _).trans hm)
  rw [abs_of_pos (by positivity)] at h1
  have h2 := stay_bound (stepLaw_int (1/T) a) (stepLaw_mean _ _) (o := a/T) (δ := 0)
    (by positivity) le_rfl (fun x hx => ?_) m hx
  · have h3 := mul_le_mul_of_nonneg_left h1 ((stay_facts (stepLaw_int (1/T) a) m).2.1 x)
    refine div_out hc hs ?_
    have := mul_le_mul_of_nonneg_left (h3.trans h2) hT.le
    field_simp at this ⊢; linarith
  · rw [add_zero, stepLaw_integral, stepLaw_integral, ← integral_const_mul]
    · refine integral_mono (((integrable_const x).add (step_int _ a)).neg.pos_part)
        ((ind_int _ x a).const_mul (a/T)) fun k => ?_
      have : (0:ℝ) ≤ 1/T*k := by positivity
      have e : 1/T*((k:ℝ)-a) = 1/T*k - a/T := by ring
      change max (-(x + 1/T*((k:ℝ)-a))) 0 ≤ a/T * (if 0 ≤ x + 1/T*((k:ℝ)-a) then (0:ℝ) else 1)
      rw [e]
      split_ifs with h0
      · rw [max_eq_right (by linarith)]; simp
      · rw [max_eq_left (by linarith)]; linarith
    · exact Measurable.ite (measurableSet_le measurable_const (measurable_const_add x))
        measurable_const measurable_const
    · fun_prop

theorem stay_left : ∃ C R : ℝ, 0 < C ∧ ∀ (T : ℝ) (a : ℝ≥0) (m : ℕ) (x : ℝ), 0 < T → R ≤ m*a →
    0 ≤ x → stay (stepLaw (-(1/T)) a) m x ≤ C * (T*x + 1 + m*a^2) / √(m*a) := by
  obtain ⟨c, R, hc, h⟩ := up_large
  refine ⟨1/c, max R 1, by positivity, fun T a m x hT hm hx => ?_⟩
  have hs : 0 < √((m:ℝ)*a) := Real.sqrt_pos.2 (by linarith [(le_max_right R 1).trans hm])
  have h1 := h (-(1/T)) a m ((le_max_left _ _).trans hm)
  rw [abs_neg, abs_of_pos (by positivity)] at h1
  have h2 := stay_bound (stepLaw_int (-(1/T)) a) (stepLaw_mean _ _) (o := 1/T) (δ := a^2/T)
    (by positivity) (by positivity) (fun x hx => ?_) m hx
  · have h3 := mul_le_mul_of_nonneg_left h1 ((stay_facts (stepLaw_int (-(1/T)) a) m).2.1 x)
    refine div_out hc hs ?_
    have := mul_le_mul_of_nonneg_left (h3.trans h2) hT.le
    field_simp at this ⊢; linarith
  · obtain ⟨m1, m2, m3, m4⟩ := poisson_centered a
    have hq : Integrable (fun k : ℕ => (((k:ℝ)-a)^2 + (2*a-1)*((k:ℝ)-a) + (a^2-a))/T)
        (poissonMeasure a) := ((m2.add (m1.const_mul _)).add (integrable_const _)).div_const _
    have hq' : ∫ k : ℕ, (((k:ℝ)-a)^2 + (2*a-1)*((k:ℝ)-a) + (a^2-a))/T ∂poissonMeasure a =
        a^2/T := by
      have i1 : Integrable (fun k : ℕ => ((k:ℝ)-a)^2 + (2*a-1)*((k:ℝ)-a)) (poissonMeasure a) :=
        m2.add (m1.const_mul _)
      rw [integral_div, integral_add i1 (integrable_const _), integral_add m2 (m1.const_mul _),
        integral_const_mul, m3, m4]
      simp
    have hind := ind_int (-(1/T)) x a
    rw [stepLaw_integral, stepLaw_integral, ← hq', ← integral_const_mul,
      ← integral_add (hind.const_mul _) hq]
    · refine integral_mono (((integrable_const x).add (step_int _ a)).neg.pos_part)
        ((hind.const_mul _).add hq) fun k => ?_
      have e : -(1/T)*((k:ℝ)-a) = a/T - k/T := by ring
      have e2 : (((k:ℝ)-a)^2 + (2*a-1)*((k:ℝ)-a) + (a^2-a))/T = k*(k-1)/T := by ring
      change max (-(x + -(1/T)*((k:ℝ)-a))) 0 ≤ 1/T * (if 0 ≤ x + -(1/T)*((k:ℝ)-a) then (0:ℝ)
        else 1) + (((k:ℝ)-a)^2 + (2*a-1)*((k:ℝ)-a) + (a^2-a))/T
      rw [e2, e]
      have ha : (0:ℝ) ≤ a/T := by positivity
      have hk : (0:ℝ) ≤ k*(k-1)/T := by
        refine div_nonneg ?_ hT.le
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have : (1:ℝ) ≤ k := by exact_mod_cast hk
          exact mul_nonneg (by positivity) (by linarith)
      split_ifs with h0
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h0; linarith
        · have h1k : (1:ℝ) ≤ k := by exact_mod_cast hk
          have : (k:ℝ)/T ≤ 1/T*1 + k*(k-1)/T := by
            rw [← sub_nonneg]
            have : 1/T*1 + k*(k-1)/T - (k:ℝ)/T = (k-1)^2/T := by ring
            rw [this]; positivity
          linarith
    · exact Measurable.ite (measurableSet_le measurable_const (measurable_const_add x))
        measurable_const measurable_const
    · fun_prop

end OracleCount.MenuOrder
