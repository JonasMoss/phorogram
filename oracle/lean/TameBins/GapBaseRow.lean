module

public import TameBins.GapBaseFree
import Mathlib.Tactic

/-!
# The counts in a row of bins without a force

`free_row`: in a curved interval, if a row of bins of length at most `η` has no force at its inner knots,
then the error of the count between any two of its knots `x < x'` is `g (x' - x)` with one number `g`
for the whole row, up to `K η² (x' - x)`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot below upto height mean)
open Gap (err err_add curved_deriv curved_cont)
open Rigid (edge force)

variable {f : ℝ → ℝ} {a b u w η c K : ℝ}

/-- The size of `f`, and its means over short intervals. -/
structure Smooth (f : ℝ → ℝ) (u w c K : ℝ) : Prop where
  c_pos : 0 < c
  K_one : 1 ≤ K
  low : ∀ x ∈ Icc u w, c ≤ f x
  diff : ∀ x ∈ Icc u w, ∀ y ∈ Icc u w, x ≤ y → |f y - f x| ≤ K * (y - x)
  mid : ∀ p q : Knot, p.1 ∈ Icc u w → q.1 ∈ Icc u w → p.1 < q.1 →
    |mean f p q - (f p.1 + f q.1) / 2| ≤ K * (q.1 - p.1) ^ 2

theorem mean_near (h : IntervalIntegrable f volume u w) (hu : u < w) {M l : ℝ}
    (hM : ∀ x ∈ Icc u w, |f x - l| ≤ M) : |(∫ x in u..w, f x) / (w - u) - l| ≤ M := by
  have h0 : 0 < w - u := sub_pos.2 hu
  have e : (∫ x in u..w, f x) / (w - u) - l = (∫ x in u..w, (f x - l)) / (w - u) := by
    rw [intervalIntegral.integral_sub h (by simp), intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := w) (C := M)
    (f := fun x => f x - l) fun x hx => by
      rw [uIoc_of_le hu.le] at hx; exact hM x (Ioc_subset_Icc_self hx)
  rwa [Real.norm_eq_abs, abs_of_pos h0] at this

theorem Smooth.dl (h : Smooth f u w c K) (hf : Density f) {p q : Knot} (hp : p.1 ∈ Icc u w)
    (hq : q.1 ∈ Icc u w) (hpq : p.1 < q.1) :
    |mean f p q - f p.1| ≤ K * (q.1 - p.1) ∧ |mean f p q - f q.1| ≤ K * (q.1 - p.1) := by
  have hK : 0 ≤ K := by linarith [h.K_one]
  have sub : Icc p.1 q.1 ⊆ Icc u w := Icc_subset_Icc hp.1 hq.2
  constructor
  · refine mean_near hf.integrable.intervalIntegrable hpq fun x hx => ?_
    refine (h.diff _ hp _ (sub hx) hx.1).trans ?_
    gcongr; exact hx.2
  · refine mean_near hf.integrable.intervalIntegrable hpq fun x hx => ?_
    rw [abs_sub_comm]
    refine (h.diff _ (sub hx) _ hq hx.2).trans ?_
    gcongr; exact hx.1

theorem exists_smooth (hf : Density f) (h : Curved f a b) (hu : a < u) (huw : u ≤ w) (hw : w < b) :
    ∃ c K, Smooth f u w c K := by
  have sub : Icc u w ⊆ Ioo a b := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hw⟩
  have hne : (Icc u w).Nonempty := nonempty_Icc.2 huw
  obtain ⟨x₀, h0, h1⟩ := isCompact_Icc.exists_isMinOn hne ((curved_cont h).mono sub)
  obtain ⟨d1, d2, d3, -, -⟩ := curved_deriv h
  have g1 : ∀ x ∈ Icc u w, HasDerivAt f (deriv f x) x := fun x hx => d1 x (sub hx)
  have g2 : ∀ x ∈ Icc u w, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx => d2 x (sub hx)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv f) (s := Icc u w)
    fun x hx => (g2 x hx).continuousAt.continuousWithinAt
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (d3.mono sub)
  have p2 := (norm_nonneg _).trans (hB₂ u (left_mem_Icc.2 huw))
  have l1 : ∀ x ∈ Icc u w, ∀ y ∈ Icc u w, |f y - f x| ≤ B₁ * |y - x| := fun x hx y hy =>
    (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (g1 z hz).hasDerivWithinAt) hB₁ hx hy
  have l2 : ∀ x ∈ Icc u w, ∀ y ∈ Icc u w, |deriv f y - deriv f x| ≤ B₂ * |y - x| := fun x hx y hy =>
    (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (g2 z hz).hasDerivWithinAt) hB₂ hx hy
  -- the first Taylor polynomial
  have l3 : ∀ x ∈ Icc u w, ∀ y ∈ Icc u w, x ≤ y →
      |f y - f x - deriv f x * (y - x)| ≤ B₂ * (y - x) ^ 2 := by
    intro x hx y hy hxy
    have k := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc x y)
      (f := fun z => f z - deriv f x * z) (f' := fun z => deriv f z - deriv f x * 1)
      (C := B₂ * (y - x)) (fun z hz => ((g1 z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).sub
        ((hasDerivAt_id z).const_mul (deriv f x))).hasDerivWithinAt) (fun z hz => by
          rw [mul_one]
          refine (l2 x hx z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).trans ?_
          rw [abs_of_nonneg (sub_nonneg.2 hz.1)]
          gcongr; exact hz.2) (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at k
    calc _ = |f y - deriv f x * y - (f x - deriv f x * x)| := by congr 1; ring
      _ ≤ _ := k
      _ = _ := by ring
  refine ⟨f x₀, max 1 (max B₁ (2 * B₂)), h.pos _ (sub h0), le_max_left _ _, fun x hx => h1 hx,
    fun x hx y hy hxy => ?_, fun p q hp hq hpq => ?_⟩
  · refine (l1 x hx y hy).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    have := (le_max_left B₁ (2 * B₂)).trans (le_max_right 1 _)
    exact mul_le_mul_of_nonneg_right this (sub_nonneg.2 hxy)
  · have hpq0 : 0 < q.1 - p.1 := sub_pos.2 hpq
    have hi := hf.integrable.intervalIntegrable (a := p.1) (b := q.1)
    have hj : IntervalIntegrable (fun x => deriv f p.1 * (x - p.1)) volume p.1 q.1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have k1 := mean_near (f := fun x => f x - deriv f p.1 * (x - p.1)) (l := f p.1)
      (M := B₂ * (q.1 - p.1) ^ 2) (hi.sub hj) hpq fun x hx => by
        have k := l3 p.1 hp x ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩ hx.1
        have e : f x - deriv f p.1 * (x - p.1) - f p.1 = f x - f p.1 - deriv f p.1 * (x - p.1) := by
          ring
        rw [e]
        refine k.trans ?_
        have : (x - p.1) ^ 2 ≤ (q.1 - p.1) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.2 hx.1) (by linarith [hx.2]) 2
        gcongr
    have k2 : ∫ x in p.1..q.1, (f x - deriv f p.1 * (x - p.1)) =
        (∫ x in p.1..q.1, f x) - deriv f p.1 * ((q.1 - p.1) ^ 2 / 2) := by
      rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul]
      congr 2
      rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
      simp
    rw [k2] at k1
    have k3 := l3 p.1 hp q.1 hq hpq.le
    have e : mean f p q - (f p.1 + f q.1) / 2 =
        ((∫ x in p.1..q.1, f x) - deriv f p.1 * ((q.1 - p.1) ^ 2 / 2)) / (q.1 - p.1) - f p.1 -
          (f q.1 - f p.1 - deriv f p.1 * (q.1 - p.1)) / 2 := by
      unfold mean; field_simp; ring
    have k4 : (2 * B₂) * (q.1 - p.1) ^ 2 ≤ max 1 (max B₁ (2 * B₂)) * (q.1 - p.1) ^ 2 := by
      gcongr; exact (le_max_right B₁ _).trans (le_max_right 1 _)
    rw [e]
    rw [abs_le] at k1 k3 ⊢
    have : 0 ≤ B₂ * (q.1 - p.1) ^ 2 := by positivity
    constructor <;> linarith [k1.1, k1.2, k3.1, k3.2]

/-- The error of the count in one bin. -/
theorem err_bin {n : ℕ} {p q : Knot} (hn : 0 < n) (h : p.1 < q.1) :
    err f n p q = (height n p q - mean f p q) * (q.1 - p.1) := by
  have h0 : q.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  have : (n : ℝ) ≠ 0 := by positivity
  unfold err height mean; field_simp

/-- **The counts in a row without a force.** -/
theorem free_row (hf : Density f) (h : Curved f a b) (hu : a < u) (huw : u < w) (hw : w < b) :
    ∃ c K r : ℝ, 0 < c ∧ 0 < K ∧ 0 < r ∧ ∀ (n N : ℕ) (z : ℕ → Knot) (η : ℝ), 0 < n → 0 < N → η ≤ r →
      (∀ j < N, (z j).1 < (z (j + 1)).1 ∧ (z (j + 1)).1 ≤ (z j).1 + η ∧ (z j).2 ≤ (z (j + 1)).2) →
      u ≤ (z 0).1 → (z N).1 ≤ w → (∀ j, j + 1 < N → force f n (z j) (z (j + 1)) (z (j + 2)) = 0) →
      -(c * ((z N).1 - (z 0).1)) ≤ err f n (z 0) (z N) →
        ∃ g, ∀ i j, i ≤ j → j ≤ N → |err f n (z i) (z j) - g * ((z j).1 - (z i).1)| ≤
          K * η ^ 2 * ((z j).1 - (z i).1) := by
  obtain ⟨c, K, hs⟩ := exists_smooth hf h hu huw.le hw
  have hc := hs.c_pos
  have hK := hs.K_one
  have r0 := rate_nonneg hc hK
  set Q := 4 * K / c * rate c K with hQ
  have Q0 : 0 ≤ Q := by positivity
  have l0 : 0 < w - u := sub_pos.2 huw
  refine ⟨c / 8, rate c K + K + Q * (w - u), min 1 (min (c / (48 * K)) (c / (4 * (Q * (w - u) + 1)))),
    by positivity, by positivity, by positivity,
    fun n N z η hn hN hη hstep h0 h1 hforce herr => ?_⟩
  obtain ⟨t1, t2⟩ := hstep 0 hN
  have η0 : 0 < η := by linarith
  have e1 : η ≤ 1 := hη.trans (min_le_left _ _)
  have e2 : η ≤ c / (48 * K) := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : η ≤ c / (4 * (Q * (w - u) + 1)) := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at e2 e3
  have mono : ∀ i j, i ≤ j → j ≤ N → (z i).1 ≤ (z j).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have mem : ∀ j ≤ N, (z j).1 ∈ Icc u w := fun j hj =>
    ⟨h0.trans (mono 0 j (by omega) hj), (mono j N hj le_rfl).trans h1⟩
  have hrow : Row c K η N (fun j => (z j).1) (fun j => height n (z j) (z (j + 1)))
      (fun j => mean f (z j) (z (j + 1))) (fun j => f (z j).1)
      (fun j => if j < N then edge f n (z j) (z (j + 1)) (z j).1 else
        edge f n (z (N - 1)) (z N) (z N).1) := by
    refine ⟨hc, hK, fun j hj => hs.low _ (mem j hj), fun j hj => ⟨(hstep j hj).1, (hstep j hj).2.1⟩,
      by linarith, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
      fun j hj => (hs.dl hf (mem j hj.le) (mem (j + 1) hj) (hstep j hj).1).1,
      fun j hj => (hs.dl hf (mem j hj.le) (mem (j + 1) hj) (hstep j hj).1).2,
      fun j hj => hs.diff _ (mem j hj.le) _ (mem (j + 1) hj) (hstep j hj).1.le,
      fun j hj => hs.mid _ _ (mem j hj.le) (mem (j + 1) hj) (hstep j hj).1⟩
    · have k1 : ((z j).2 : ℝ) ≤ (z (j + 1)).2 := by exact_mod_cast (hstep j hj).2.2
      exact div_nonneg (sub_nonneg.2 k1) (mul_nonneg n.cast_nonneg (sub_nonneg.2 (hstep j hj).1.le))
    · simp only [hj, ite_true]; rfl
    · by_cases k : j + 1 < N
      · simp only [k, ite_true]
        have := hforce j k
        unfold force at this
        rw [sub_eq_zero.1 this]; rfl
      · obtain rfl : N = j + 1 := by omega
        simp only [lt_irrefl, ite_false, Nat.add_sub_cancel]; rfl
  -- the sums
  have sum {g M : ℝ} (hg : ∀ j < N,
      |height n (z j) (z (j + 1)) - mean f (z j) (z (j + 1)) - g| ≤ M) :
      ∀ i j, i ≤ j → j ≤ N → |err f n (z i) (z j) - g * ((z j).1 - (z i).1)| ≤
        M * ((z j).1 - (z i).1) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simp [err]
    | succ j hj ih =>
      intro hN'
      have i1 := ih (by omega)
      have i2 := hstep j (by omega)
      have i5 := sub_nonneg.2 i2.1.le
      rw [err_add hf.integrable n (z i) (z j), err_bin hn i2.1]
      have i3 := mul_le_mul_of_nonneg_right (hg j (by omega)) i5
      nth_rw 1 [← abs_of_nonneg i5] at i3
      rw [← abs_mul] at i3
      rw [abs_le] at i1 i3 ⊢
      constructor <;> linarith [i1.1, i1.2, i3.1, i3.2]
  -- a bin with a height that is not small
  obtain ⟨i, hi, hb⟩ : ∃ i < N, mean f (z i) (z (i + 1)) - c / 8 ≤ height n (z i) (z (i + 1)) := by
    by_contra! k
    have k1 : ∀ j, j ≤ N → 0 < j → err f n (z 0) (z j) < -(c / 8 * ((z j).1 - (z 0).1)) := by
      intro j
      induction j with
      | zero => intro _ h; omega
      | succ j ih =>
        intro hj _
        have i2 := hstep j (by omega)
        have i3 := k j (by omega)
        rw [err_add hf.integrable n (z 0) (z j), err_bin hn i2.1]
        have i4 : (height n (z j) (z (j + 1)) - mean f (z j) (z (j + 1))) *
            ((z (j + 1)).1 - (z j).1) < -(c / 8) * ((z (j + 1)).1 - (z j).1) :=
          mul_lt_mul_of_pos_right (by linarith) (sub_pos.2 i2.1)
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp only [err, sub_self, zero_div, intervalIntegral.integral_same] at i4 ⊢
          linarith
        · have := ih (by omega) hj0
          linarith
    exact absurd herr (k1 N le_rfl hN).not_ge
  have len : (z N).1 - (z 0).1 ≤ w - u := by linarith
  have len0 : 0 ≤ (z N).1 - (z 0).1 := sub_nonneg.2 (mono 0 N (by omega) le_rfl)
  obtain ⟨g, hg⟩ := hrow.flat (by
    show Q * η ^ 2 * ((z N).1 - (z 0).1) ≤ c / 4
    have : η ^ 2 ≤ η := by nlinarith
    calc Q * η ^ 2 * ((z N).1 - (z 0).1) ≤ Q * η * (w - u) := by gcongr
      _ ≤ c / 4 := by nlinarith) hi hb
  refine ⟨g, sum fun j hj => (hg j hj).trans ?_⟩
  show (rate c K + K + Q * ((z N).1 - (z 0).1)) * η ^ 2 ≤ _
  gcongr

end TameBins.Base
