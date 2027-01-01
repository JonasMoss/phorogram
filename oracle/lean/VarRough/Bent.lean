module

public import CountClt.Force
import Mathlib.Tactic

/-! # The bias of a long bin for a function that is only nearly linear

`CountClt.Steep` asks that all difference quotients lie in [1,Λ]. A density in H¹ does not have
this at any scale. It is only close to a line on a cell of length n^{-1/3}. `Bent` keeps what the
proof of the forced knot uses: a split of a bin of length at least 1/2 frees h₁h₂(h₁+h₂)/4, and a
bin of length at least 1 costs little more than a part of it. `Bent.of_near`: this holds for every
continuous function that is close enough to a line with slope at least 2. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot SharpRisk OracleCount.CountClt

/-- The bias behaves as for slopes in [1,Λ], for long bins only. -/
structure Bent (Λ : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  bias_split : ∀ {l m r : ℝ}, l ≤ m → m ≤ r → 1/2 ≤ r - l →
    bias φ l m + bias φ m r + (m-l)*(r-m)*(r-l)/4 ≤ bias φ l r
  bias_grow : ∀ {l p q r : ℝ}, l ≤ p → p < q → q ≤ r → 1 ≤ r - l →
    bias φ l r ≤ bias φ p q + ((p-l) + (r-q)) * (Λ^2*(r-l)^2)

variable {Λ : ℝ} {φ : ℝ → ℝ} {l p q r m : ℝ}

theorem Bent.reflect (h : Bent Λ φ) : Bent Λ fun x => -φ (-x) where
  cont := (h.cont.comp continuous_neg).neg
  bias_split {l m r} h1 h2 h3 := by
    have := h.bias_split (l := -r) (m := -m) (r := -l) (by linarith) (by linarith) (by linarith)
    simp only [bias_reflect]
    linarith
  bias_grow {l p q r} h1 h2 h3 h4 := by
    have := h.bias_grow (l := -r) (p := -q) (q := -p) (r := -l) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [bias_reflect]
    refine this.trans (le_of_eq ?_)
    ring

/-- What a split frees, exactly. -/
theorem bias_gap (hc : Continuous φ) (h1 : l < m) (h2 : m < r) :
    bias φ l r = bias φ l m + bias φ m r +
      ((m-l)*(∫ x in m..r, φ x) - (r-m)*(∫ x in l..m, φ x))^2/((m-l)*(r-m)*(r-l)) := by
  have hsq (a b : ℝ) : IntervalIntegrable (fun x => φ x ^ 2) volume a b :=
    (hc.pow 2).intervalIntegrable _ _
  rw [bias_expand hc h1, bias_expand hc h2, bias_expand hc (h1.trans h2),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable l m)
      (hc.intervalIntegrable m r),
    ← intervalIntegral.integral_add_adjacent_intervals (hsq l m) (hsq m r)]
  have a1 : m - l ≠ 0 := (sub_pos.mpr h1).ne'
  have a2 : r - m ≠ 0 := (sub_pos.mpr h2).ne'
  have a3 : r - l ≠ 0 := (sub_pos.mpr (h1.trans h2)).ne'
  field_simp
  ring

/-- The parts of a bin have no more bias than the bin. -/
theorem bias_parts (hc : Continuous φ) (h1 : l ≤ m) (h2 : m ≤ r) :
    bias φ l m + bias φ m r ≤ bias φ l r := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [bias_self]
  rcases h2.eq_or_lt with rfl | h2
  · simp [bias_self]
  rw [bias_gap hc h1 h2]
  have : 0 ≤ (m-l)*(r-m)*(r-l) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith [div_nonneg (sq_nonneg ((m-l)*(∫ x in m..r, φ x) - (r-m)*(∫ x in l..m, φ x))) this]

/-- A smaller interval has a smaller bias. -/
theorem bias_part (hc : Continuous φ) (h1 : l ≤ p) (h2 : p ≤ q) (h3 : q ≤ r) :
    bias φ p q ≤ bias φ l r := by
  linarith [bias_parts hc h1 (h2.trans h3), bias_parts hc h2 h3, bias_nonneg (f := φ) h1,
    bias_nonneg (f := φ) h3]

/-- The integral of a function that is close to a line. -/
theorem int_near (hc : Continuous φ) {a c η : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, |φ x - (a*x + c)| ≤ η) :
    |(∫ x in l..r, φ x) - (r-l)*(a*(l+r)/2 + c)| ≤ η*(r-l) := by
  have h1 : (∫ x in l..r, φ x) - (r-l)*(a*(l+r)/2 + c) = ∫ x in l..r, (φ x - (a*x + c)) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => a*x + c).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous fun x => a*x).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (f := fun x => φ x - (a*x + c)) (C := η) fun x hx => h x (by
      rw [uIoc_of_le hlr] at hx; exact Ioc_subset_Icc_self hx)
  rwa [← h1, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr)] at h2

/-- **The gain of a split** of a bin on which φ is close to a line. -/
theorem gap_line (hc : Continuous φ) {a c η : ℝ} (h1 : l < m) (h2 : m < r)
    (h : ∀ x ∈ Icc l r, |φ x - (a*x + c)| ≤ η) (hη : 8*η ≤ |a| *(r-l)) :
    bias φ l m + bias φ m r + a^2*((m-l)*(r-m)*(r-l))/16 ≤ bias φ l r := by
  have hA : 0 < m - l := by linarith
  have hB : 0 < r - m := by linarith
  have hS : 0 < r - l := by linarith
  rw [bias_gap hc h1 h2]
  have i1 := abs_le.mp (int_near hc h1.le fun x hx => h x ⟨hx.1, hx.2.trans h2.le⟩)
  have i2 := abs_le.mp (int_near hc h2.le fun x hx => h x ⟨h1.le.trans hx.1, hx.2⟩)
  set I := ∫ x in l..m, φ x
  set J := ∫ x in m..r, φ x
  have hP : 0 < (m-l)*(r-m) := mul_pos hA hB
  have k1 := mul_le_mul_of_nonneg_left i2.1 hA.le
  have k2 := mul_le_mul_of_nonneg_left i1.2 hB.le
  have k1' := mul_le_mul_of_nonneg_left i2.2 hA.le
  have k2' := mul_le_mul_of_nonneg_left i1.1 hB.le
  have k0 := mul_le_mul_of_nonneg_left hη hP.le
  have k3 : (m-l)*(r-m)*(|a| *(r-l))/4 ≤ |(m-l)*J - (r-m)*I| := by
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg h0] at k0 ⊢
      refine le_trans ?_ (le_abs_self _); linarith
    · rw [abs_of_nonpos h0] at k0 ⊢
      refine le_trans ?_ (neg_le_abs _); linarith
  have k4 := pow_le_pow_left₀ (by positivity) k3 2
  rw [sq_abs] at k4
  have k5 : a^2*((m-l)*(r-m)*(r-l))/16 ≤
      ((m-l)*J - (r-m)*I)^2/((m-l)*(r-m)*(r-l)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) k4
    rw [← sq_abs a]; ring
  linarith

/-- **A function close to a line is bent.** -/
theorem Bent.of_near (hc : Continuous φ) {a c η : ℝ} (h : ∀ x, |φ x - (a*x + c)| ≤ η)
    (ha : 2 ≤ a) (hη : η ≤ 1/8) (hΛ : a + 1/4 ≤ Λ) : Bent Λ φ where
  cont := hc
  bias_split {l m r} h1 h2 h3 := by
    rcases h1.eq_or_lt with rfl | h1
    · simp [bias_self]
    rcases h2.eq_or_lt with rfl | h2
    · simp [bias_self]
    rw [bias_gap hc h1 h2]
    have i1 := abs_le.mp (int_near hc h1.le fun x _ => h x)
    have i2 := abs_le.mp (int_near hc h2.le fun x _ => h x)
    set I := ∫ x in l..m, φ x
    set J := ∫ x in m..r, φ x
    have hA : 0 < m - l := by linarith
    have hB : 0 < r - m := by linarith
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (h 0)
    have k1 := mul_le_mul_of_nonneg_left i2.1 hA.le
    have k2 := mul_le_mul_of_nonneg_left i1.2 hB.le
    have k3 : (m-l)*(r-m)*(r-l)/2 ≤ (m-l)*J - (r-m)*I := by
      have k4 : 0 ≤ (m-l)*(r-m)*(a*(r-l)/2 - 2*η - (r-l)/2) :=
        mul_nonneg (mul_pos hA hB).le (by nlinarith)
      linarith
    have k5 : 0 < (m-l)*(r-m)*(r-l) := mul_pos (mul_pos hA hB) (by linarith)
    have k6 := pow_le_pow_left₀ (by linarith) k3 2
    have k7 : (m-l)*(r-m)*(r-l)/4 ≤ ((m-l)*J - (r-m)*I)^2/((m-l)*(r-m)*(r-l)) := by
      rw [le_div_iff₀ k5]; linarith
    linarith
  bias_grow {l p q r} h1 h2 h3 h4 := by
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (h 0)
    obtain ⟨c', hcd⟩ : ∃ c', c' = (∫ x in p..q, φ x)/(q-p) := ⟨_, rfl⟩
    have hq : 0 < q - p := by linarith
    have hi (a b : ℝ) : IntervalIntegrable (fun x => (c' - φ x)^2) volume a b :=
      ((continuous_const.sub hc).pow 2).intervalIntegrable _ _
    have i1 := abs_le.mp (int_near hc h2.le fun x _ => h x)
    have hb (x : ℝ) (hx : x ∈ Icc l r) : (c' - φ x)^2 ≤ Λ^2*(r-l)^2 := by
      rw [← mul_pow]
      have i2 := abs_le.mp (h x)
      have c1 : a*(p+q)/2 + c - η ≤ c' := by rw [hcd, le_div_iff₀ hq]; linarith [i1.1]
      have c2 : c' ≤ a*(p+q)/2 + c + η := by rw [hcd, div_le_iff₀ hq]; linarith [i1.2]
      have d1 : a*((p+q)/2 - x) ≤ a*(r-l) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by linarith)
      have d2 : a*(x - (p+q)/2) ≤ a*(r-l) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith)
      have d3 : (a + 1/4)*(r-l) ≤ Λ*(r-l) := by gcongr
      exact sq_le_sq' (by linarith [i2.2]) (by linarith [i2.1])
    have hp (a b : ℝ) (hab : a ≤ b) (ha : l ≤ a) (hb' : b ≤ r) :
        ∫ x in a..b, (c' - φ x)^2 ≤ (b-a) * (Λ^2*(r-l)^2) := by
      refine (intervalIntegral.integral_mono_on hab (hi _ _) intervalIntegrable_const
        fun x hx => hb x ⟨ha.trans hx.1, hx.2.trans hb'⟩).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
    refine (bias_le hc (h1.trans (h2.le.trans h3)) c').trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi l p) (hi p r),
      ← intervalIntegral.integral_add_adjacent_intervals (hi p q) (hi q r)]
    have e : ∫ x in p..q, (c' - φ x)^2 = bias φ p q := by
      rw [bias_mean (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← hcd]
      congr 1; ext x; ring
    have := hp l p h1 le_rfl (by linarith)
    have := hp q r h3 (by linarith) le_rfl
    rw [e]; linarith

/-- Only the values on [-R,R] matter: extend with the slope of the line. -/
theorem extend_near {R : ℝ} (hR : 0 ≤ R) (hc : Continuous φ) {a c η : ℝ}
    (h : ∀ x, -R ≤ x → x ≤ R → |φ x - (a*x + c)| ≤ η) : ∃ ψ, Continuous ψ ∧
      (∀ x, |ψ x - (a*x + c)| ≤ η) ∧
      ∀ l r, -R ≤ l → l ≤ r → r ≤ R → bias ψ l r = bias φ l r := by
  let k (x : ℝ) : ℝ := max (-R) (min x R)
  have c1 (x : ℝ) : -R ≤ k x := le_max_left _ _
  have c2 (x : ℝ) : k x ≤ R := max_le (by linarith) (min_le_right _ _)
  have c5 (x : ℝ) (h1 : -R ≤ x) (h2 : x ≤ R) : k x = x := by
    simp only [k, min_eq_left h2, max_eq_right h1]
  have hk : Continuous k := by fun_prop
  refine ⟨fun x => φ (k x) + a*(x - k x), by fun_prop, fun x => ?_, ?_⟩
  · have := h (k x) (c1 x) (c2 x)
    rwa [show φ (k x) + a*(x - k x) - (a*x + c) = φ (k x) - (a*k x + c) by ring]
  · intro l r h1 h2 h3
    have hp (x : ℝ) (h1 : -R ≤ x) (h2 : x ≤ R) :
        prim (fun x => φ (k x) + a*(x - k x)) x = prim φ x := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      have hz := uIcc_subset_Icc (a₂ := -R) (b₂ := R) ⟨by linarith, hR⟩ ⟨h1, h2⟩ hz
      simp only [c5 z hz.1 hz.2, sub_self, mul_zero, add_zero]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h2] at hz
    simp only [hp l h1 (h2.trans h3), hp r (h1.trans h2) h3,
      c5 z (h1.trans hz.1) (hz.2.trans h3), sub_self, mul_zero, add_zero]

end OracleCount.VarRough
