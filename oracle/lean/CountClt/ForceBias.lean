module

public import SharpRisk.Squares
import Mathlib.Tactic

/-! # The bias of a bin for a function with slopes in [1,Λ]

`bias_split`: a split of a bin frees at least h₁h₂(h₁+h₂)/4. `bias_grow`: the bias of a bin is at
most the one of a smaller bin plus the added length times Λ² times the square of the length.
`SharpRisk.bias` is the bias in the loss of a histogram. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CountClt
open GeneralPilot SharpRisk

/-- All difference quotients of φ are between 1 and Λ. -/
structure Steep (Λ : ℝ) (φ : ℝ → ℝ) : Prop where
  lower : ∀ s t, s ≤ t → t - s ≤ φ t - φ s
  upper : ∀ s t, s ≤ t → φ t - φ s ≤ Λ * (t - s)

variable {Λ : ℝ} {φ : ℝ → ℝ} {l p q r m : ℝ}

theorem Steep.cont (h : Steep Λ φ) : Continuous φ := by
  have hΛ : 0 ≤ Λ := by
    have := h.lower 0 1 (by norm_num)
    have := h.upper 0 1 (by norm_num)
    linarith
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x y => ?_).continuous
  change |φ x - φ y| ≤ Λ * |x - y|
  rcases le_total x y with hxy | hxy
  · have h1 := h.lower x y hxy
    rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h.upper x y hxy
  · have h1 := h.lower y x hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h.upper y x hxy

/-- The reflected function has the same slopes. -/
theorem Steep.reflect (h : Steep Λ φ) : Steep Λ fun x => -φ (-x) where
  lower s t hst := by have := h.lower (-t) (-s) (by linarith); linarith
  upper s t hst := by have := h.upper (-t) (-s) (by linarith); linarith

/-- The bias with the mean written as an integral over the bin. -/
theorem bias_mean (h1 : IntervalIntegrable φ volume 0 l) (h2 : IntervalIntegrable φ volume 0 r) :
    bias φ l r = ∫ x in l..r, (φ x - (∫ y in l..r, φ y) / (r - l))^2 := by
  rw [bias, prim, prim, intervalIntegral.integral_interval_sub_left h2 h1]

/-- **Local units.** The bias of the rescaled function φ(x) = (f(τ+ux)-c)/κ. -/
theorem bias_scale {f : ℝ → ℝ} (hf : Continuous f) {τ u κ : ℝ} (hu : 0 < u) (hκ : κ ≠ 0)
    (c : ℝ) (hlr : l < r) : bias (fun x => (f (τ+u*x) - c)/κ) l r =
      bias f (τ+u*l) (τ+u*r) / (κ^2*u) := by
  have hg : Continuous fun x => (f (τ+u*x) - c)/κ := by fun_prop
  have hw : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  have hs (F : ℝ → ℝ) : ∫ x in l..r, F (τ+u*x) = u⁻¹ * ∫ x in (τ+u*l)..(τ+u*r), F x := by
    rw [intervalIntegral.integral_comp_add_mul _ hu.ne', smul_eq_mul]
  rw [bias_mean (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    bias_mean (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have e1 : ∫ x in l..r, (f (τ+u*x) - c)/κ =
      (u⁻¹ * (∫ x in (τ+u*l)..(τ+u*r), f x) - (r-l)*c)/κ := by
    have hi : IntervalIntegrable (fun x => f (τ+u*x)) volume l r :=
      (by fun_prop : Continuous fun x => f (τ+u*x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi
      intervalIntegrable_const, hs f, intervalIntegral.integral_const, smul_eq_mul]
  rw [e1]
  set I := ∫ x in (τ+u*l)..(τ+u*r), f x
  have e2 : (fun x => ((f (τ+u*x) - c)/κ - (u⁻¹*I - (r-l)*c)/κ/(r-l))^2) =
      fun x => (fun z => (f z - I/(τ+u*r-(τ+u*l)))^2/κ^2) (τ+u*x) := by
    ext x
    rw [show τ+u*r-(τ+u*l) = u*(r-l) by ring]
    have := hu.ne'
    field_simp
    ring
  rw [e2, hs fun z => (f z - I/(τ+u*r-(τ+u*l)))^2/κ^2, intervalIntegral.integral_div]
  field_simp

theorem bias_neg (φ : ℝ → ℝ) (l r : ℝ) : bias (fun x => -φ x) l r = bias φ l r := by
  simp only [bias, prim, intervalIntegral.integral_neg]
  congr 1; ext x; ring

theorem bias_reflect (φ : ℝ → ℝ) (l r : ℝ) : bias (fun x => -φ (-x)) l r = bias φ (-r) (-l) := by
  have e (x : ℝ) : prim (fun x => -φ (-x)) x = prim φ (-x) := by
    simp only [prim, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_symm]
    simp
  simp only [bias, e]
  rw [← intervalIntegral.integral_comp_neg]
  congr 1; ext x
  rw [show -l - -r = r - l by ring,
    show prim φ (-l) - prim φ (-r) = -(prim φ (-r) - prim φ (-l)) by ring, neg_div]
  ring

theorem bias_expand (hf : Continuous φ) (h : l < r) :
    bias φ l r = (∫ x in l..r, φ x ^ 2) - (∫ x in l..r, φ x)^2/(r-l) := by
  rw [int_sq_split h (hf.intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _),
    bias_mean (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  ring

theorem Steep.int_left (h : Steep Λ φ) (hlm : l ≤ m) :
    ∫ x in l..m, φ x ≤ (m-l) * φ m - (m-l)^2/2 := by
  have h1 : ∫ x in l..m, φ x ≤ ∫ x in l..m, ((φ m - m) + x) :=
    intervalIntegral.integral_mono_on hlm (h.cont.intervalIntegrable _ _)
      ((continuous_const.add continuous_id).intervalIntegrable _ _)
      fun x hx => by have := h.lower x m hx.2; linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
    smul_eq_mul] at h1
  linarith

theorem Steep.int_right (h : Steep Λ φ) (hmr : m ≤ r) :
    (r-m) * φ m + (r-m)^2/2 ≤ ∫ x in m..r, φ x := by
  have h1 : ∫ x in m..r, ((φ m - m) + x) ≤ ∫ x in m..r, φ x :=
    intervalIntegral.integral_mono_on hmr
      ((continuous_const.add continuous_id).intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)
      fun x hx => by have := h.lower m x hx.1; linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
    smul_eq_mul] at h1
  linarith

/-- **A split.** It frees at least h₁h₂(h₁+h₂)/4. -/
theorem Steep.bias_split (h : Steep Λ φ) (h1 : l ≤ m) (h2 : m ≤ r) :
    bias φ l m + bias φ m r + (m-l)*(r-m)*(r-l)/4 ≤ bias φ l r := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [bias_self]
  rcases h2.eq_or_lt with rfl | h2
  · simp [bias_self]
  have hc := h.cont
  have hi := h.int_left h1.le
  have hj := h.int_right h2.le
  have hsq (a b : ℝ) : IntervalIntegrable (fun x => φ x ^ 2) volume a b :=
    (hc.pow 2).intervalIntegrable _ _
  rw [bias_expand hc h1, bias_expand hc h2, bias_expand hc (h1.trans h2),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable l m)
      (hc.intervalIntegrable m r),
    ← intervalIntegral.integral_add_adjacent_intervals (hsq l m) (hsq m r)]
  set I := ∫ x in l..m, φ x
  set J := ∫ x in m..r, φ x
  obtain ⟨a, ha⟩ : ∃ a, a = m - l := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = r - m := ⟨_, rfl⟩
  have hab : r - l = a + b := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [hab, ← ha, ← hb]
  rw [← ha] at hi
  rw [← hb] at hj
  have h3 : a*b*(a+b)/2 ≤ a*J - b*I := by
    have := mul_le_mul_of_nonneg_left hi hb0.le
    have := mul_le_mul_of_nonneg_left hj ha0.le
    linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : a*b*(a+b)/4 ≤ (a*J-b*I)^2/(a*b*(a+b)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h6 : (a*J-b*I)^2/(a*b*(a+b)) = I^2/a + J^2/b - (I+J)^2/(a+b) := by field_simp; ring
  linarith

/-- A smaller interval has a smaller bias. -/
theorem Steep.bias_sub (h : Steep Λ φ) (h1 : l ≤ p) (h2 : p ≤ q) (h3 : q ≤ r) :
    bias φ p q ≤ bias φ l r := by
  have h4 := h.bias_split h1 (h2.trans h3)
  have h5 := h.bias_split h2 h3
  have h6 := bias_nonneg (f := φ) h1
  have h7 := bias_nonneg (f := φ) h3
  have h8 : 0 ≤ (p-l)*(r-p)*(r-l)/4 := div_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (by linarith)) (by linarith)) (by norm_num)
  have h9 : 0 ≤ (q-p)*(r-q)*(r-p)/4 := div_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (by linarith)) (by linarith)) (by norm_num)
  linarith

/-- **A longer bin.** -/
theorem Steep.bias_grow (h : Steep Λ φ) (h1 : l ≤ p) (h2 : p < q) (h3 : q ≤ r) :
    bias φ l r ≤ bias φ p q + ((p-l) + (r-q)) * (Λ^2*(r-l)^2) := by
  have hc := h.cont
  obtain ⟨c, hcd⟩ : ∃ c, c = (∫ x in p..q, φ x)/(q-p) := ⟨_, rfl⟩
  have hm (x y : ℝ) (hxy : x ≤ y) : φ x ≤ φ y := by have := h.lower x y hxy; linarith
  have hq : 0 < q - p := by linarith
  have c1 : φ p ≤ c := by
    rw [hcd, le_div_iff₀ hq]
    have := h.int_right h2.le
    nlinarith [sq_nonneg (q-p)]
  have c2 : c ≤ φ q := by
    rw [hcd, div_le_iff₀ hq]
    have := h.int_left h2.le
    nlinarith [sq_nonneg (q-p)]
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (c - φ x)^2) volume a b :=
    ((continuous_const.sub hc).pow 2).intervalIntegrable _ _
  have hb (x : ℝ) (hx : x ∈ Icc l r) : (c - φ x)^2 ≤ Λ^2*(r-l)^2 := by
    rw [← mul_pow]
    have := h.upper l r (by linarith)
    have := hm l x hx.1
    have := hm x r hx.2
    have := hm l p h1
    have := hm q r h3
    exact sq_le_sq' (by linarith) (by linarith)
  have hp (a b : ℝ) (hab : a ≤ b) (ha : l ≤ a) (hb' : b ≤ r) :
      ∫ x in a..b, (c - φ x)^2 ≤ (b-a) * (Λ^2*(r-l)^2) := by
    refine (intervalIntegral.integral_mono_on hab (hi _ _) intervalIntegrable_const
      fun x hx => hb x ⟨ha.trans hx.1, hx.2.trans hb'⟩).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  refine (bias_le hc (h1.trans (h2.le.trans h3)) c).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi l p) (hi p r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi p q) (hi q r)]
  have e : ∫ x in p..q, (c - φ x)^2 = bias φ p q := by
    rw [bias_mean (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← hcd]
    congr 1; ext x; ring
  have := hp l p h1 le_rfl (by linarith)
  have := hp q r h3 (by linarith) le_rfl
  rw [e]; linarith

/-- **The noise is above each of its tangents.** -/
theorem noise_tangent (x c : ℝ) {D : ℝ} (hD : 0 < D) : 2*c*x - c^2*D ≤ x^2/D := by
  rw [le_div_iff₀ hD]; nlinarith [sq_nonneg (x - c*D)]

end OracleCount.CountClt
