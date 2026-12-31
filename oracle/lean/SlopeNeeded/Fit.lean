module

public import SlopeNeeded.Swap
import Mathlib.Tactic

/-! # One window, two functions

`Fit`: a patch of short bins with a small loss for a function that is nearly linear. `Win`: in a
window the error of the empirical distribution function oscillates between zero and a parabola. So
there are good bins for f, and also good bins for f + D, where D is nearly linear with the slope σ.
`Win.gain`: any partition of the window can be improved for f or for f + D by σ²ℓ³/200, where ℓ is
the length of the inner part of the window. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {f D Φ : ℝ → ℝ} {p q l r u v z w o κ ϱ : ℝ}

/-! ### Short bins with a small loss -/

/-- C is a partition of [u,v] into bins of length at most w with loss at most (v-u)ϱ². -/
structure Fit (Φ : ℝ → ℝ) (X : Fin n → ℝ) (w ϱ u v : ℝ) (C : Bins) : Prop where
  patch : Patch (fun _ => True) u v C
  short : ∀ e ∈ C, e.2 - e.1 ≤ w
  loss : lossOf Φ X C ≤ (v-u)*ϱ^2

theorem Fit.append {C' : Bins} (h : Fit Φ X w ϱ u v C) (k : Fit Φ X w ϱ v z C') (h1 : u ≤ v)
    (h2 : v ≤ z) : Fit Φ X w ϱ u z (C ∪ C') := by
  refine ⟨h.patch.append k.patch h1 h2, fun e he => ?_, ?_⟩
  · exact (Finset.mem_union.mp he).elim (h.short e) (k.short e)
  · rw [h.patch.lossOf_append k.patch]
    linarith [h.loss, k.loss]

/-- A bin that is short, on which Φ varies little, and with a small mass error. -/
structure GoodBin (Φ : ℝ → ℝ) (X : Fin n → ℝ) (w ϱ l r : ℝ) : Prop where
  lt : l < r
  short : r - l ≤ w
  bound : ∃ o κ, 0 ≤ o ∧ 0 ≤ κ ∧ o + κ ≤ ϱ ∧ (∀ x ∈ Icc l r, |Φ x - Φ l| ≤ o) ∧
    |massErr Φ X l r| ≤ κ*(r-l)

theorem GoodBin.fit (hΦ : Continuous Φ) (h : GoodBin Φ X w ϱ l r) : Fit Φ X w ϱ l r {(l,r)} := by
  obtain ⟨hlt, hs, o, κ, ho, hκ, hϱ, h1, h2⟩ := h
  have hw := sub_pos.mpr hlt
  refine ⟨bin_patch hlt, by simpa using hs, ?_⟩
  rw [loss_bin]
  refine (one_bin hΦ X hlt (Φ l)).trans ?_
  have i1 : (∫ t in l..r, (Φ t - Φ l)^2) ≤ (r-l)*o^2 := by
    refine (intervalIntegral.integral_mono_on hlt.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const (c := o^2)) fun x hx => sq_le_sq' ?_ ?_).trans_eq (by simp)
    · exact (abs_le.mp (h1 x hx)).1
    · exact (abs_le.mp (h1 x hx)).2
  have i2 : massErr Φ X l r ^ 2/(r-l) ≤ (r-l)*κ^2 := by
    rw [div_le_iff₀ hw, ← sq_abs]
    calc _ ≤ (κ*(r-l))^2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  have i3 : (o+κ)^2 ≤ ϱ^2 := pow_le_pow_left₀ (by positivity) hϱ 2
  nlinarith [mul_le_mul_of_nonneg_left i3 hw.le, mul_nonneg ho hκ, mul_nonneg hw.le (mul_nonneg ho hκ)]

theorem fit_seq (hΦ : Continuous Φ) (e : ℕ → ℝ) (N : ℕ)
    (h : ∀ i < N, GoodBin Φ X w ϱ (e i) (e (i+1))) :
    e 0 ≤ e N ∧ ∃ C, Fit Φ X w ϱ (e 0) (e N) C := by
  induction N with
  | zero => exact ⟨le_rfl, ∅, empty_patch _, by simp, by simp [lossOf]⟩
  | succ N ih =>
    obtain ⟨h1, C, hC⟩ := ih fun i hi => h i (by omega)
    have h2 := h N (by omega)
    exact ⟨h1.trans h2.lt.le, _, hC.append (h2.fit hΦ) h1 h2.lt.le⟩

/-- Equal bins of length between h/2 and h. -/
theorem fit_equal (hΦ : Continuous Φ) {h : ℝ} (hh : 0 < h) (hv : h ≤ v - u)
    (H : ∀ l r, u ≤ l → r ≤ v → h/2 ≤ r-l → r-l ≤ h → GoodBin Φ X w ϱ l r) :
    ∃ C, Fit Φ X w ϱ u v C := by
  set N := ⌈(v-u)/h⌉₊ with hN
  have h0 : 1 ≤ (v-u)/h := (one_le_div hh).mpr hv
  have h1 : (v-u)/h ≤ N := Nat.le_ceil _
  have h2 : (N:ℝ) ≤ 2*((v-u)/h) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (v-u)/h by linarith)]
  have hN0 : (0:ℝ) < N := by linarith
  have hs1 : (v-u)/N ≤ h := by
    rw [div_le_iff₀ hN0]; rwa [div_le_iff₀ hh, mul_comm] at h1
  have hs2 : h/2 ≤ (v-u)/N := by
    rw [le_div_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ h/2 by positivity)
    refine this.trans_eq ?_
    field_simp
  have hs0 : 0 < (v-u)/N := by linarith
  obtain ⟨-, C, hC⟩ := fit_seq (X := X) (w := w) (ϱ := ϱ) hΦ (fun i : ℕ => u + i*((v-u)/N)) N fun i hi => by
    have hi1 : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast hi
    have h3 := mul_le_mul_of_nonneg_right hi1 hs0.le
    rw [mul_div_cancel₀ _ hN0.ne'] at h3
    have h4 : 0 ≤ (i:ℝ)*((v-u)/N) := by positivity
    refine H _ _ (by linarith) (by linarith) ?_ ?_ <;> push_cast <;> linarith
  refine ⟨C, ?_⟩
  simpa [mul_div_cancel₀ (v-u) hN0.ne'] using hC

/-- The loss for another function. -/
theorem loss_change (hf : Continuous f) (hΦ : Continuous Φ) (X : Fin n → ℝ) (hpq : p ≤ q)
    {a : ℝ → Prop} (hB : Patch a p q B) :
    lossOf Φ X B ≤ 2*lossOf f X B + 2*∫ x in p..q, (Φ x - f x)^2 := by
  have hG : Continuous fun x => (Φ x - f x)^2 := by fun_prop
  have h1 := patch_sum (fun r => ∫ x in (0:ℝ)..r, (Φ x - f x)^2) hB hpq
  simp only [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _)] at h1
  rw [← h1, lossOf, lossOf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hlt := (hB.proper e he).2.1
  have i1 (F : ℝ → ℝ) (hF : Continuous F) (k : ℝ) :
      IntervalIntegrable (fun x => (F x - k)^2) volume e.1 e.2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [binLossOf, binLossOf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((i1 f hf _).const_mul 2) ((hG.intervalIntegrable _ _).const_mul 2)]
  refine intervalIntegral.integral_mono_on hlt.le (i1 Φ hΦ _)
    (((i1 f hf _).const_mul 2).add ((hG.intervalIntegrable _ _).const_mul 2)) fun x _ => ?_
  nlinarith [sq_nonneg (Φ x - 2*f x + sampleHeight X e.1 e.2)]

/-! ### The window -/

/-- Error of the empirical distribution function. -/
def cdfDev (f : ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := leftCDF X x - prim f x

theorem massErr_dev (f : ℝ → ℝ) (X : Fin n → ℝ) (h : l ≤ r) :
    massErr f X l r = cdfDev f X r - cdfDev f X l := by
  rw [massErr, sampleMass_eq X h, cdfDev, cdfDev]; ring

/-- A window [p,q] with the inner part [y, y+2Mh]. f is nearly linear with the slope a and D with
the slope σ. The error of the empirical distribution function is near c outside of the inner part and
at the even points, and near a parabola with the second derivative σ at the odd points. -/
structure Win (f D : ℝ → ℝ) (X : Fin n → ℝ) (a σ h μ e κ c y p q : ℝ) (M : ℕ) : Prop where
  cont : Continuous f
  contD : Continuous D
  h0 : 0 < h
  M1 : 1 ≤ M
  p1 : p ≤ y - h
  p2 : y - μ ≤ p
  q1 : y + 2*M*h + h ≤ q
  q2 : q ≤ y + 2*M*h + μ
  lin : ∀ x ∈ Icc p q, ∀ x' ∈ Icc p q, |f x - f x' - a*(x-x')| ≤ e
  linD : ∀ x ∈ Icc p q, |D x - σ*(x-(y+M*h))| ≤ e
  flat : ∀ x ∈ Icc p q, x ≤ y ∨ y + 2*M*h ≤ x → |cdfDev f X x - c| ≤ κ
  even : ∀ j ≤ M, |cdfDev f X (y+2*j*h) - c| ≤ κ
  odd : ∀ j < M, |cdfDev f X (y+(2*j+1)*h) - c - σ/2*((2*j+1)*h*((2*j+1)*h-2*M*h))| ≤ κ

variable {a σ h μ e c y : ℝ} {M : ℕ}

theorem Win.e0 (W : Win f D X a σ h μ e κ c y p q M) : 0 ≤ e ∧ 0 ≤ κ ∧ h ≤ μ ∧ p ≤ q := by
  have h0 := W.h0
  have hM : 0 ≤ 2*(M:ℝ)*h := by positivity
  have hpq : p ≤ q := by linarith [W.p1, W.q1]
  exact ⟨(abs_nonneg _).trans (W.lin p ⟨le_rfl, hpq⟩ p ⟨le_rfl, hpq⟩),
    (abs_nonneg _).trans (W.even 0 (Nat.zero_le _)), by linarith [W.p1, W.p2], hpq⟩

/-- Good bins for f. -/
theorem Win.fit (W : Win f D X a σ h μ e κ c y p q M) (hϱ : 2*(|a|+|σ|)*h + 4*e + 4*κ/h ≤ ϱ) :
    ∃ C₁ C₂ C₃, Fit f X (2*h) ϱ p y C₁ ∧ Fit f X (2*h) ϱ y (y+2*M*h) C₂ ∧
      Fit f X (2*h) ϱ (y+2*M*h) q C₃ := by
  have hh := W.h0
  obtain ⟨he, hκ, hμ, hpq⟩ := W.e0
  have hM : 0 ≤ 2*(M:ℝ)*h := by positivity
  have hp := W.p1
  have hq := W.q1
  have hσ := mul_nonneg (abs_nonneg σ) hh.le
  have key (l r : ℝ) (hl : p ≤ l) (hr : r ≤ q) (h1 : h/2 ≤ r-l) (h2 : r-l ≤ 2*h)
      (h3 : |cdfDev f X l - c| ≤ κ) (h4 : |cdfDev f X r - c| ≤ κ) : GoodBin f X (2*h) ϱ l r := by
    refine ⟨by linarith, h2, |a| * (2*h) + e, 4*κ/h, by positivity, by positivity, by linarith,
      fun x hx => ?_, ?_⟩
    · have k1 := W.lin x ⟨hl.trans hx.1, hx.2.trans hr⟩ l ⟨hl, by linarith⟩
      have k2 : |a*(x-l)| ≤ |a| * (2*h) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      have := abs_add_le (f x - f l - a*(x-l)) (a*(x-l))
      rw [sub_add_cancel] at this
      linarith
    · rw [massErr_dev f X (by linarith)]
      have k1 : 2*κ ≤ 4*κ/h*(r-l) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*κ/h by positivity)
        refine le_trans (le_of_eq ?_) this; field_simp; ring
      rw [abs_le] at h3 h4 ⊢
      constructor <;> linarith
  obtain ⟨C₁, h1⟩ := fit_equal (X := X) (w := 2*h) (ϱ := ϱ) W.cont hh (show h ≤ y - p by linarith)
    fun l r hl hr g1 g2 => key l r hl (by linarith) g1 (by linarith)
      (W.flat l ⟨hl, by linarith⟩ (.inl (by linarith)))
      (W.flat r ⟨by linarith, by linarith⟩ (.inl hr))
  obtain ⟨-, C₂, h2⟩ := fit_seq (X := X) (w := 2*h) (ϱ := ϱ) W.cont (fun j : ℕ => y+2*j*h) M
    fun j hj => by
      have hj1 : ((j+1:ℕ):ℝ) ≤ M := by exact_mod_cast hj
      have hj2 := mul_le_mul_of_nonneg_right hj1 hh.le
      have hj3 : 0 ≤ (j:ℝ)*h := by positivity
      push_cast at hj2
      refine key _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (W.even j hj.le) (W.even (j+1) hj)
  obtain ⟨C₃, h3⟩ := fit_equal (X := X) (w := 2*h) (ϱ := ϱ) W.cont hh
    (show h ≤ q - (y+2*M*h) by linarith)
    fun l r hl hr g1 g2 => key l r (by linarith) hr g1 (by linarith)
      (W.flat l ⟨by linarith, by linarith⟩ (.inr hl))
      (W.flat r ⟨by linarith, hr⟩ (.inr (by linarith)))
  refine ⟨C₁, C₂, C₃, h1, ?_, h3⟩
  simpa using h2

/-- The knots for f + D in units of h. -/
def oddKnot (M j : ℕ) : ℕ := min (2*j-1) (2*M)

/-- Good bins for f + D in the inner part. -/
theorem Win.fitD (W : Win f D X a σ h μ e κ c y p q M)
    (hϱ : 2*(|a|+|σ|)*h + 4*e + 4*κ/h ≤ ϱ) :
    ∃ C, Fit (fun x => f x + D x) X (2*h) ϱ y (y+2*M*h) C := by
  have hh := W.h0
  obtain ⟨he, hκ, hμ, hpq⟩ := W.e0
  have hM : 0 ≤ 2*(M:ℝ)*h := by positivity
  have hp := W.p1
  have hq := W.q1
  have hM1 := W.M1
  -- the path at the knots
  have hpath (j : ℕ) : |cdfDev f X (y+oddKnot M j*h) - c -
      σ/2*(oddKnot M j*h*(oddKnot M j*h-2*M*h))| ≤ κ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := W.even 0 (Nat.zero_le _)
      simpa [oddKnot] using this
    rcases le_or_gt j M with h1 | h1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have e1 : oddKnot M (i+1) = 2*i+1 := by unfold oddKnot; omega
      have := W.odd i (by omega)
      rw [e1]; push_cast; exact this
    · have e1 : oddKnot M j = 2*M := by unfold oddKnot; omega
      have := W.even M le_rfl
      rw [e1]; push_cast; simpa using this
  have hF : Continuous fun x => f x + D x := W.cont.add W.contD
  obtain ⟨-, C, hC⟩ := fit_seq (X := X) (w := 2*h) (ϱ := ϱ) hF (fun j : ℕ => y+oddKnot M j*h) (M+1)
    fun j hj => by
      have g1 : oddKnot M j + 1 ≤ oddKnot M (j+1) ∧ oddKnot M (j+1) ≤ oddKnot M j + 2 ∧
        oddKnot M (j+1) ≤ 2*M := by unfold oddKnot; omega
      have k1 : (oddKnot M j:ℝ) + 1 ≤ oddKnot M (j+1) := by exact_mod_cast g1.1
      have k2 : (oddKnot M (j+1):ℝ) ≤ oddKnot M j + 2 := by exact_mod_cast g1.2.1
      have k3 : (oddKnot M (j+1):ℝ) ≤ 2*M := by exact_mod_cast g1.2.2
      have k0 : (0:ℝ) ≤ oddKnot M j := by positivity
      have P1 := hpath j
      have P2 := hpath (j+1)
      set u := (oddKnot M j:ℝ)*h with hu
      set v := (oddKnot M (j+1):ℝ)*h with hv
      have m1 : u + h ≤ v := by have := mul_le_mul_of_nonneg_right k1 hh.le; linarith
      have m2 : v ≤ u + 2*h := by have := mul_le_mul_of_nonneg_right k2 hh.le; linarith
      have m3 : v ≤ 2*M*h := mul_le_mul_of_nonneg_right k3 hh.le
      have m0 : 0 ≤ u := by positivity
      have hin (x : ℝ) (hx : x ∈ Icc (y+u) (y+v)) : x ∈ Icc p q :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨by linarith, by linarith, |a| * (2*h) + |σ| * (2*h) + 3*e, 4*κ/h + e, by positivity,
        by positivity, by linarith, fun x hx => ?_, ?_⟩
      · have q0 := hin (y+u) ⟨le_rfl, by linarith⟩
        have q1 := W.lin x (hin x hx) (y+u) q0
        have q2 := W.linD x (hin x hx)
        have q3 := W.linD (y+u) q0
        have q4 (b : ℝ) : |b*(x-(y+u))| ≤ |b| * (2*h) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
        have q5 := abs_le.mp (q4 a)
        have q6 := abs_le.mp (q4 σ)
        rw [abs_le] at q1 q2 q3 ⊢
        constructor <;> linarith
      · have e1 : massErr (fun x => f x + D x) X (y+u) (y+v) =
            cdfDev f X (y+v) - cdfDev f X (y+u) - ∫ x in (y+u)..(y+v), D x := by
          rw [← massErr_dev f X (by linarith), massErr, massErr, prim_sub hF, prim_sub W.cont,
            intervalIntegral.integral_add (W.cont.intervalIntegrable _ _)
              (W.contD.intervalIntegrable _ _)]
          ring
        have hl : Continuous fun x : ℝ => σ*(x-(y+M*h)) := by fun_prop
        have e2 : (∫ x in (y+u)..(y+v), σ*(x-(y+M*h))) =
            σ/2*(v*(v-2*M*h)) - σ/2*(u*(u-2*M*h)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
          ring
        have e3 : |(∫ x in (y+u)..(y+v), D x) - ∫ x in (y+u)..(y+v), σ*(x-(y+M*h))| ≤ e*(v-u) := by
          rw [← intervalIntegral.integral_sub (W.contD.intervalIntegrable _ _)
            (hl.intervalIntegrable _ _), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e) fun x hx => ?_).trans_eq ?_
          · rw [uIoc_of_le (by linarith)] at hx
            exact W.linD x (hin x ⟨hx.1.le, hx.2⟩)
          · rw [abs_of_nonneg (by linarith)]; ring
        have e4 : 2*κ ≤ 4*κ/h*(v-u) := by
          have := mul_le_mul_of_nonneg_left (show h ≤ v-u by linarith)
            (show 0 ≤ 4*κ/h by positivity)
          rw [div_mul_cancel₀ _ hh.ne'] at this
          linarith
        rw [e2] at e3
        rw [e1]
        rw [abs_le] at P1 P2 e3 ⊢
        constructor <;> linarith
  refine ⟨C, ?_⟩
  have e0 : oddKnot M 0 = 0 := by simp [oddKnot]
  have e1 : oddKnot M (M+1) = 2*M := by unfold oddKnot; omega
  simp only [e0, e1] at hC
  push_cast at hC
  simpa using hC

private theorem int_sq (m l r : ℝ) : (∫ x in l..r, (x-m)^2) = ((r-m)^3-(l-m)^3)/3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]; norm_num

/-- **One window.** Any partition of the window can be improved for f or for f + D. -/
theorem Win.gain (W : Win f D X a σ h μ e κ c y p q M) (hσ : σ ≠ 0)
    (hϱ : 2*(|a|+|σ|)*h + 4*e + 4*κ/h ≤ |σ| * (2*M*h)/100) (hμ : μ ≤ 2*M*h/2000)
    {A : ℝ → Prop} (hB : Patch A p q B) :
    ∃ C, Patch (fun _ => True) p q C ∧ (∀ b ∈ C, b.2 - b.1 ≤ 2*h) ∧
      (σ^2*(2*M*h)^3/200 ≤ lossOf f X B - lossOf f X C ∨
        σ^2*(2*M*h)^3/200 ≤ lossOf (fun x => f x + D x) X B - lossOf (fun x => f x + D x) X C) := by
  have hh := W.h0
  obtain ⟨he, hκ, hμ0, hpq⟩ := W.e0
  have hM : (1:ℝ) ≤ M := by exact_mod_cast W.M1
  have hσ' := abs_pos.mpr hσ
  have hp := W.p1
  have hq := W.q1
  have hp2 := W.p2
  have hq2 := W.q2
  set ℓ := 2*(M:ℝ)*h with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set s := |σ| * ℓ with hs
  have hs0 : 0 < s := by positivity
  have hs2 : σ^2*ℓ^3 = ℓ*s^2 := by rw [hs, mul_pow |σ|, sq_abs]; ring
  have hκh : 0 ≤ 4*κ/h := by positivity
  have hah : 0 ≤ 2*(|a|+|σ|)*h := by positivity
  have hes : e ≤ s/400 := by linarith
  obtain ⟨C₁, C₂, C₃, F1, F2, F3⟩ := W.fit hϱ
  obtain ⟨C₂', F2'⟩ := W.fitD hϱ
  have hF : Continuous fun x => f x + D x := W.cont.add W.contD
  have hy1 : p ≤ y := by linarith
  have hy2 : y ≤ y + ℓ := by linarith
  have hy3 : y + ℓ ≤ q := by linarith
  have F := (F1.append F2 hy1 hy2).append F3 (hy1.trans hy2) hy3
  have P1 := (F1.patch.append F2'.patch hy1 hy2)
  have P := P1.append F3.patch (hy1.trans hy2) hy3
  have hD2 : Continuous fun x => D x ^ 2 := W.contD.pow 2
  have hap := apart W.cont hF X hpq hB
  simp only [add_sub_cancel_left] at hap
  -- the two functions are far apart
  have hQ : ℓ*s^2*(1/24 - 1/160000) ≤ ∫ x in p..q, D x ^ 2 := by
    have q1 : (∫ x in y..y+ℓ, D x ^ 2) ≤ ∫ x in p..q, D x ^ 2 :=
      intervalIntegral.integral_mono_interval hy1 hy2 hy3
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hD2.intervalIntegrable _ _)
    have q2 : (∫ x in y..y+ℓ, (σ^2/2*(x-(y+M*h))^2 - e^2)) ≤ ∫ x in y..y+ℓ, D x ^ 2 := by
      refine intervalIntegral.integral_mono_on hy2 (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hD2.intervalIntegrable _ _) fun x hx => ?_
      have k1 := W.linD x ⟨hy1.trans hx.1, hx.2.trans hy3⟩
      have k2 : (D x - σ*(x-(y+M*h)))^2 ≤ e^2 := sq_le_sq' (abs_le.mp k1).1 (abs_le.mp k1).2
      nlinarith [sq_nonneg (2*D x - σ*(x-(y+M*h)))]
    have q3 : (∫ x in y..y+ℓ, (σ^2/2*(x-(y+M*h))^2 - e^2)) = σ^2*ℓ^3/24 - ℓ*e^2 := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, int_sq,
        intervalIntegral.integral_const, smul_eq_mul]
      rw [hℓ]; ring
    have q4 : e^2 ≤ (s/400)^2 := pow_le_pow_left₀ he hes 2
    have q5 := mul_le_mul_of_nonneg_left q4 hℓ0.le
    rw [q3, hs2] at q2
    linarith
  have hrs : (s/100)^2 = s^2/10000 := by ring
  have hA : 0 ≤ ℓ*s^2 := by positivity
  have hB' : μ*s^2 ≤ ℓ*s^2/2000 := by
    have := mul_le_mul_of_nonneg_right hμ (sq_nonneg s); linarith
  rcases le_total (lossOf (fun x => f x + D x) X B) (lossOf f X B) with hc | hc
  · refine ⟨_, F.patch, F.short, .inl ?_⟩
    have h1 := F.loss
    have h2 : (q-p)*(s/100)^2 ≤ (ℓ+2*μ)*(s/100)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hs2]
    rw [hrs] at h1 h2
    linarith
  · refine ⟨_, P, fun b hb => ?_, .inr ?_⟩
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact (Finset.mem_union.mp hb).elim (F1.short b) (F2'.short b)
      · exact F3.short b hb
    have hm (u v : ℝ) (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) (hl : v - u ≤ μ) :
        (∫ x in u..v, (f x + D x - f x)^2) ≤ μ*((51/100)^2*s^2) := by
      simp only [add_sub_cancel_left]
      refine (intervalIntegral.integral_mono_on huv (hD2.intervalIntegrable _ _)
        (intervalIntegrable_const (c := ((51/100)^2*s^2))) fun x hx => ?_).trans ?_
      · have k1 := W.linD x ⟨hu.trans hx.1, hx.2.trans hv⟩
        have k2 : |σ*(x-(y+M*h))| ≤ |σ| * (ℓ/2+ℓ/2000) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ hσ'.le
          have e1 : (M:ℝ)*h = ℓ/2 := by rw [hℓ]; ring
          rw [e1, abs_le]; constructor <;> linarith [hx.1, hx.2]
        have k3 : |D x| ≤ 51/100*s := by
          have := abs_add_le (D x - σ*(x-(y+M*h))) (σ*(x-(y+M*h)))
          rw [sub_add_cancel] at this
          have e2 : |σ| * (ℓ/2+ℓ/2000) = s/2+s/2000 := by rw [hs]; ring
          rw [e2] at k2; linarith
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) k3 2
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
    have l1 := loss_change W.cont hF X hy1 F1.patch
    have l3 := loss_change W.cont hF X hy3 F3.patch
    have m1 := hm p y le_rfl hy1 (by linarith) (by linarith)
    have m3 := hm (y+ℓ) q (by linarith) hy3 le_rfl (by linarith)
    have n1 := F1.loss
    have n2 := F2'.loss
    have n3 := F3.loss
    have o1 : (y-p)*(s/100)^2 ≤ μ*(s/100)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have o3 : (q-(y+ℓ))*(s/100)^2 ≤ μ*(s/100)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [P1.lossOf_append F3.patch, F1.patch.lossOf_append F2'.patch, hs2]
    rw [hrs] at n1 n2 n3 o1 o3
    linarith

end OracleCount.SlopeNeeded
