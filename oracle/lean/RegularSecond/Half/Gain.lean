module

public import RegularSecond.Basic

/-! # The gain of one Poisson count

For a bin with expected count l put g = N - (N - l)². It is at most 2l, one more observation adds at
most 2l, and in the Poisson model it is centered with variance 2l². -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- What a bin with expected count l can gain at most when it holds N observations. -/
def binGain (l : ℝ) (N : ℕ) : ℝ := N - (N - l) ^ 2

theorem binGain_zero_le (l : ℝ) : binGain l 0 ≤ 0 := by
  unfold binGain
  push_cast
  nlinarith [sq_nonneg l]

theorem binGain_le {l : ℝ} (hl : 0 ≤ l) (N : ℕ) : binGain l N ≤ 2 * l := by
  unfold binGain
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · push_cast; nlinarith
  · have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    rcases eq_or_lt_of_le (show 1 ≤ N from hN) with h | h
    · rw [← h]; push_cast; nlinarith
    · have h2 : (2:ℝ) ≤ N := by exact_mod_cast h
      nlinarith [sq_nonneg ((N:ℝ) - l - 1), sq_nonneg ((N:ℝ) - l - 1/2)]

/-- Extra observations and a slightly larger bin cost little. -/
theorem binGain_add_le {l l' : ℝ} (h0 : 0 ≤ l') (h : l' ≤ l) (N e : ℕ) :
    binGain l (N + e) ≤ binGain l' N + 2 * l * e + 2 * (l - l') * N := by
  unfold binGain
  push_cast
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (e:ℝ) ≤ e ^ 2 := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp
    · have : (1:ℝ) ≤ e := by exact_mod_cast h
      nlinarith
  have h2 : 0 ≤ (l - l') * (l + l') := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hN he]

private def Expect (r : ℝ≥0) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Integrable f (poissonMeasure r) ∧ (∫ n, f n ∂poissonMeasure r) = a

variable {r : ℝ≥0} {f g : ℕ → ℝ} {a b : ℝ}

private theorem Expect.add (hf : Expect r f a) (hg : Expect r g b) :
    Expect r (fun n => f n + g n) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Expect.mul (hf : Expect r f a) (c : ℝ) : Expect r (fun n => c * f n) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private theorem Expect.const (r : ℝ≥0) (c : ℝ) : Expect r (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩

private theorem Expect.eq (hf : Expect r f a) (hfg : ∀ n, f n = g n) (hab : a = b) :
    Expect r g b := by rwa [← funext hfg, ← hab]

private theorem Expect.shift (hf : Expect r (fun n => f (n+1)) a) :
    Expect r (fun n => (n:ℝ) * f n) (r*a) := by
  let p := fun n : ℕ => exp (-(r:ℝ)) * r ^ n / (n.factorial:ℝ)
  have he (n : ℕ) : p (n+1) * ((n+1:ℕ) : ℝ) = (r:ℝ) * p n := by
    unfold p
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hint : Integrable (fun n : ℕ => (n:ℝ)*f n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
    convert ((integrable_poissonMeasure_iff.mp hf.1).mul_left (r:ℝ)) using 1
    funext n
    change p (n+1) * ‖((n+1:ℕ) : ℝ) * f (n+1)‖ = ↑r * (p n * ‖f (n+1)‖)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, he, mul_assoc]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint, (hasSum_integral_poissonMeasure hint).summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, smul_eq_mul]
  rw [← hf.2, integral_poissonMeasure' hf.1, ← tsum_mul_left]
  simp only [smul_eq_mul]
  apply tsum_congr
  intro n
  change p (n+1) * (((n+1:ℕ) : ℝ) * f (n+1)) = ↑r * (p n * f (n+1))
  rw [← mul_assoc, he, mul_assoc]

/-- $\mathbb Eg=0$ and $\mathbb Eg^2=2l^2$. -/
theorem binGain_moments (r : ℝ≥0) :
    Integrable (binGain r) (poissonMeasure r) ∧
    Integrable (fun k => binGain r k ^ 2) (poissonMeasure r) ∧
    (∫ k, binGain r k ∂poissonMeasure r) = 0 ∧
    (∫ k, binGain r k ^ 2 ∂poissonMeasure r) = 2 * (r:ℝ) ^ 2 := by
  have m0 := Expect.const r 1
  have m1 : Expect r (fun k => (k:ℝ)) r :=
    (Expect.shift (f := fun _ => 1) m0).eq (by intro; ring) (by ring)
  have m2 : Expect r (fun k => (k:ℝ) ^ 2) ((r:ℝ) ^ 2 + r) :=
    (Expect.shift (f := fun k => (k:ℝ)) ((m1.add m0).eq (by intro; push_cast; ring) rfl)).eq
      (by intro; ring) (by ring)
  have m3 : Expect r (fun k => (k:ℝ) ^ 3) ((r:ℝ) ^ 3 + 3 * (r:ℝ) ^ 2 + r) :=
    (Expect.shift (f := fun k => (k:ℝ) ^ 2) (((m2.add (m1.mul 2)).add m0).eq
      (by intro; push_cast; ring) rfl)).eq (by intro; ring) (by ring)
  have m4 : Expect r (fun k => (k:ℝ) ^ 4) ((r:ℝ) ^ 4 + 6 * (r:ℝ) ^ 3 + 7 * (r:ℝ) ^ 2 + r) :=
    (Expect.shift (f := fun k => (k:ℝ) ^ 3) ((((m3.add (m2.mul 3)).add (m1.mul 3)).add m0).eq
      (by intro; push_cast; ring) rfl)).eq (by intro; ring) (by ring)
  have c := Expect.const r
  have h1 : Expect r (binGain r) 0 :=
    (((m2.mul (-1)).add (m1.mul (1 + 2 * r))).add (c (-(r:ℝ) ^ 2))).eq
      (by intro; unfold binGain; ring) (by ring)
  have h2 : Expect r (fun k => binGain r k ^ 2) (2 * (r:ℝ) ^ 2) :=
    ((((m4.add (m3.mul (-2 * (1 + 2 * r)))).add
      (m2.mul ((1 + 2 * r) ^ 2 + 2 * r ^ 2))).add (m1.mul (-2 * (1 + 2 * r) * r ^ 2))).add
        (c ((r:ℝ) ^ 4))).eq (by intro; unfold binGain; ring) (by ring)
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- A one-sided bound for the exponential moments. -/
theorem binGain_mgf {t : ℝ} (ht : 0 ≤ t) (hr : 2 * t * r ≤ 1) :
    Integrable (fun k => exp (t * binGain r k)) (poissonMeasure r) ∧
    (∫ k, exp (t * binGain r k) ∂poissonMeasure r) ≤ exp (2 * t ^ 2 * r ^ 2) := by
  obtain ⟨i1, i2, e1, e2⟩ := binGain_moments r
  have hle (k : ℕ) : t * binGain r k ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (binGain_le r.coe_nonneg k) ht
    linarith
  have key (k : ℕ) : exp (t * binGain r k) ≤ 1 + t * binGain r k + t ^ 2 * binGain r k ^ 2 := by
    have h := hle k
    set x := t * binGain r k
    rw [show t ^ 2 * binGain r k ^ 2 = x ^ 2 by simp only [x]; ring]
    rcases le_or_gt (-1) x with h1 | h1
    · have := Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨h1, h⟩)
      linarith [(abs_le.mp this).2]
    · have : exp x ≤ 1 := exp_le_one_iff.mpr (by linarith)
      nlinarith
  have i0 : Integrable (fun k => exp (t * binGain r k)) (poissonMeasure r) :=
    Integrable.of_bound (C := exp 1) (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_exp]; exact exp_le_exp.mpr (hle k))
  refine ⟨i0, ?_⟩
  have j1 : Integrable (fun k => 1 + t * binGain r k) (poissonMeasure r) :=
    (integrable_const 1).add (i1.const_mul t)
  calc _ ≤ ∫ k, (1 + t * binGain r k + t ^ 2 * binGain r k ^ 2) ∂poissonMeasure r :=
        integral_mono i0 (j1.add (i2.const_mul _)) key
    _ = 2 * t ^ 2 * r ^ 2 + 1 := by
        rw [integral_add j1 (i2.const_mul _), integral_add (integrable_const 1) (i1.const_mul t),
          integral_const_mul, integral_const_mul, e1, e2]
        simp
        ring
    _ ≤ _ := add_one_le_exp _

end OracleCount.RegularSecond
