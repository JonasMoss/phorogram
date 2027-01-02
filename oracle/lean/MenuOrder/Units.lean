import MenuOrder.Gain
import MiddleCut.Near
import SharpRisk.Squares

/-! # The bias of a density with slope near 1

If φ is within η of the identity on [-R,R], and its increments are bounded by those of a function G
that grows at most like the identity plus η, then the bias of φ satisfies `Bias`. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.MenuOrder

theorem bias_poly {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (h : l < r) :
    SharpRisk.bias f l r = (∫ x in l..r, f x ^ 2) - (∫ x in l..r, f x)^2/(r-l) := by
  have h1 := (SharpRisk.int_sub_sq (hf.intervalIntegrable l r)
    ((hf.pow 2).intervalIntegrable l r) ((prim f r - prim f l)/(r-l))).2
  have : 0 < r-l := sub_pos.2 h
  unfold SharpRisk.bias
  rw [h1, prim_sub hf]
  field_simp
  ring

/-- The bias of two bins and of their union, with the difference of the means. -/
theorem bias_merge {f : ℝ → ℝ} (hf : Continuous f) {u v w : ℝ} (h1 : u < v) (h2 : v < w) :
    SharpRisk.bias f u w = SharpRisk.bias f u v + SharpRisk.bias f v w + (v-u)*(w-v)/(w-u) *
      ((∫ x in v..w, f x)/(w-v) - (∫ x in u..v, f x)/(v-u))^2 := by
  rw [bias_poly hf h1, bias_poly hf h2, bias_poly hf (h1.trans h2),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable u v)
      (hf.intervalIntegrable v w),
    ← intervalIntegral.integral_add_adjacent_intervals (f := fun x => f x ^ 2)
      ((hf.pow 2).intervalIntegrable u v) ((hf.pow 2).intervalIntegrable v w)]
  have x0 : 0 < v-u := by linarith
  have y0 : 0 < w-v := by linarith
  have z0 : 0 < w-u := by linarith
  field_simp
  ring

theorem mean_point {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (h : l < r) :
    ∃ y ∈ Icc l r, (∫ x in l..r, f x)/(r-l) = f y := by
  obtain ⟨y, hy, e⟩ := exists_deriv_eq_slope (fun x => ∫ t in l..x, f t) h
    (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) l).continuousOn
    (fun x _ => (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt).differentiableAt.differentiableWithinAt)
  refine ⟨y, ⟨hy.1.le, hy.2.le⟩, ?_⟩
  rw [(intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).deriv] at e
  simp only [intervalIntegral.integral_same, sub_zero] at e
  exact e.symm

variable {φ G : ℝ → ℝ} {R η : ℝ}

theorem bias_of_near (hφ : Continuous φ) (hη : 0 ≤ η) (hη1 : η ≤ 1/2)
    (near : ∀ s ∈ Icc (-R) R, |φ s - s| ≤ η)
    (var : ∀ x y, -R ≤ x → x ≤ y → y ≤ R → |φ y - φ x| ≤ G y - G x)
    (grow : ∀ x y, -R ≤ x → x ≤ y → y ≤ R → G y - G x ≤ y - x + η) :
    Bias (SharpRisk.bias φ) G R (5*η) := by
  have ii (a b c : ℝ) : IntervalIntegrable (fun x => (φ x - c)^2) volume a b :=
    ((hφ.sub continuous_const).pow 2).intervalIntegrable _ _
  have osc {x y a b : ℝ} (ha : -R ≤ a) (hb : b ≤ R) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (φ x - φ y)^2 ≤ (b-a+5*η)^2 := by
    have h1 := abs_le.1 (near x ⟨ha.trans hx.1, hx.2.trans hb⟩)
    have h2 := abs_le.1 (near y ⟨ha.trans hy.1, hy.2.trans hb⟩)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  have sub {a b c : ℝ} (h : a ≤ b) {D : ℝ} (hD : ∀ x ∈ Icc a b, (φ x - c)^2 ≤ D) :
      ∫ x in a..b, (φ x - c)^2 ≤ (b-a)*D := by
    refine (intervalIntegral.integral_mono_on h (ii a b c) intervalIntegrable_const hD).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have comm (a b c : ℝ) : ∫ x in a..b, (c - φ x)^2 = ∫ x in a..b, (φ x - c)^2 := by
    congr 1; ext x; ring
  have grid {a b c d e : ℝ} : (∫ x in a..b, (φ x - e)^2) + ∫ x in b..c, (φ x - e)^2 =
      ∫ x in a..c, (φ x - e)^2 :=
    intervalIntegral.integral_add_adjacent_intervals (ii _ _ _) (ii _ _ _)
  refine ⟨fun u => SharpRisk.bias_self φ u, fun u v _ h _ => SharpRisk.bias_nonneg h, ?_, ?_, ?_, ?_,
    ?_, ?_, fun x y h1 h2 h3 => ⟨(abs_nonneg _).trans (var x y h1 h2 h3), ?_⟩⟩
  · intro u u' v' v h1 h2 h3 h4 h5
    obtain ⟨y, -, hy⟩ := SharpRisk.mean_value hφ (h2.trans (h3.trans h4))
    have e1 := SharpRisk.bias_le hφ h3 (φ y)
    rw [comm] at e1
    rw [hy]
    refine e1.trans (intervalIntegral.integral_mono_interval h2 h3 h4
      (ae_of_all _ fun x => sq_nonneg _) (ii _ _ _))
  · intro u v h1 h2 h3 h4
    have hL : MiddleCut.Line φ (-R) R (-R) 1 η := fun x hx => by
      have := near x hx
      rwa [show -R + 1*(x- -R) = x by ring]
    rcases hη.eq_or_lt with h0 | h0
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := MiddleCut.bias_ge hφ hL (η := δ) h1 h2 h3 hδ
      rw [← h0] at this ⊢
      have h5 : (v-u)^3 ≤ 2^3 := pow_le_pow_left₀ (by linarith) h4 3
      simp only [one_pow, one_mul, mul_zero, zero_pow two_ne_zero, zero_div, zero_mul, sub_zero] at this ⊢
      nlinarith
    · have := MiddleCut.bias_ge hφ hL (η := η) h1 h2 h3 h0
      rw [show η^2/η = η by field_simp] at this
      have h5 : (v-u)^3 ≤ 2^3 := pow_le_pow_left₀ (by linarith) h4 3
      simp only [one_pow, one_mul] at this
      nlinarith
  · intro u v h1 h2 h3 h4
    have e1 := SharpRisk.bias_le hφ h2 ((u+v)/2)
    rw [comm] at e1
    refine e1.trans ?_
    have h5 (x : ℝ) : HasDerivAt (fun x => (x-(u+v)/2)^3/3 + (2*η+η^2)*x)
        ((x-(u+v)/2)^2 + (2*η+η^2)) x := by
      have := ((((hasDerivAt_id x).sub_const ((u+v)/2)).pow 3).div_const 3).add
        ((hasDerivAt_id x).const_mul (2*η+η^2))
      exact this.congr_deriv (by simp only [id]; push_cast; ring)
    have c5 : Continuous fun x : ℝ => (x-(u+v)/2)^2 + (2*η+η^2) := by fun_prop
    have h6 := intervalIntegral.integral_mono_on h2 (ii u v ((u+v)/2)) (c5.intervalIntegrable _ _)
      fun x hx => by
        have h1 := abs_le.1 (near x ⟨h1.trans hx.1, hx.2.trans h3⟩)
        have h2 : |x-(u+v)/2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
        have h3 := abs_le.1 h2
        change _ ≤ (x-(u+v)/2)^2 + (2*η+η^2)
        have e : φ x - (u+v)/2 = (x-(u+v)/2) + (φ x - x) := by ring
        rw [e]
        generalize x-(u+v)/2 = p at h2 h3
        generalize φ x - x = q at h1
        have h7 : p*q ≤ η := by
          have : |p*q| ≤ 1*η := by
            rw [abs_mul]; exact mul_le_mul h2 (abs_le.2 h1) (abs_nonneg _) zero_le_one
          linarith [le_abs_self (p*q)]
        have h8 : q^2 ≤ η^2 := sq_le_sq' h1.1 h1.2
        nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h5 x)
      (c5.intervalIntegrable _ _)] at h6
    refine h6.trans ?_
    have h9 : (2*η+η^2)*(v-u) ≤ (2*η+η^2)*2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h10 : (v-(u+v)/2)^3/3 - (u-(u+v)/2)^3/3 = (v-u)^3/12 := by ring
    nlinarith
  · intro u v v' h1 h2 h3 h4
    obtain ⟨y, hy, e⟩ := SharpRisk.mean_value hφ h2
    have e1 := SharpRisk.bias_le hφ (h2.trans h3) (φ y)
    rw [comm, ← grid (b := v) (d := 0)] at e1
    rw [e]
    have := sub (a := v) (b := v') (c := φ y) h3 fun x hx =>
      osc h1 h4 ⟨h2.trans hx.1, hx.2⟩ ⟨hy.1, hy.2.trans h3⟩
    linarith
  · intro u' u v h1 h2 h3 h4
    obtain ⟨y, hy, e⟩ := SharpRisk.mean_value hφ h3
    have e1 := SharpRisk.bias_le hφ (h2.trans h3) (φ y)
    rw [comm, ← grid (b := u) (d := 0)] at e1
    rw [e]
    have := sub (a := u') (b := u) (c := φ y) h2 fun x hx =>
      osc h1 h4 ⟨hx.1, hx.2.trans h3⟩ ⟨h2.trans hy.1, hy.2⟩
    linarith
  · intro u v w h1 h2 h3 h4
    rw [bias_merge hφ h2 h3]
    obtain ⟨p, hp, ep⟩ := mean_point hφ h2
    obtain ⟨q, hq, eq⟩ := mean_point hφ h3
    rw [ep, eq]
    have hpq := hp.2.trans hq.1
    have e1 := var p q (h1.trans hp.1) hpq (hq.2.trans h4)
    have e2 := var u p h1 hp.1 (by linarith [hp.2])
    have e3 := var q w (by linarith [hq.1]) hq.2 h4
    have e4 : (φ q - φ p)^2 ≤ (G w - G u)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_nonneg (φ p - φ u), abs_nonneg (φ w - φ q)]) 2
    have : 0 ≤ (v-u)*(w-v)/(w-u) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have := mul_le_mul_of_nonneg_left e4 this
    linarith
  · linarith [grow x y h1 h2 h3]

end OracleCount.MenuOrder
