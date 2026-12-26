module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Means of a binomial number

`binMean m q Φ` is the mean of `Φ` for the number of successes in `m` trials with chance `q`. It is
defined by adding one trial after the other. `bin_step`: one more trial changes the mean of a
function bounded by 1 by at most `√(q/((1-q)(m+1)))`. This uses only the variance. `bin_thin`: a
binomial number of trials. `bin_compare` puts both together: only the mean `mq` matters if `q` is
small.
-/

open Finset
noncomputable section
@[expose] public section
namespace TwoNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℝ} {m : ℕ}

/-- The mean of `Φ` for a binomial number. -/
def binMean (q : ℝ) : ℕ → (ℕ → E) → E
  | 0, Φ => Φ 0
  | m + 1, Φ => (1 - q) • binMean q m Φ + q • binMean q m fun j => Φ (j + 1)

theorem binMean_succ (q : ℝ) (m : ℕ) (Φ : ℕ → E) : binMean q (m + 1) Φ =
    (1 - q) • binMean q m Φ + q • binMean q m fun j => Φ (j + 1) := rfl

theorem binMean_add (q : ℝ) (m : ℕ) (Φ Ψ : ℕ → E) :
    binMean q m (fun j => Φ j + Ψ j) = binMean q m Φ + binMean q m Ψ := by
  induction m generalizing Φ Ψ with
  | zero => rfl
  | succ m ih => simp only [binMean_succ, ih]; module

theorem binMean_smul (q : ℝ) (m : ℕ) (c : ℝ) (Φ : ℕ → E) :
    binMean q m (fun j => c • Φ j) = c • binMean q m Φ := by
  induction m generalizing Φ with
  | zero => rfl
  | succ m ih => simp only [binMean_succ, ih]; module

theorem binMean_sub (q : ℝ) (m : ℕ) (Φ Ψ : ℕ → E) :
    binMean q m (fun j => Φ j - Ψ j) = binMean q m Φ - binMean q m Ψ := by
  have h := binMean_add q m Φ fun j => (-1 : ℝ) • Ψ j
  rw [binMean_smul] at h
  simpa [sub_eq_add_neg] using h

theorem binMean_const (q : ℝ) (m : ℕ) (c : E) : binMean q m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binMean_succ, ih]; module

/-- The formula with binomial coefficients. -/
theorem binMean_sum (q : ℝ) (m : ℕ) (Φ : ℕ → E) : binMean q m Φ =
    ∑ j ∈ range (m + 1), ((m.choose j : ℝ) * (q ^ j * (1 - q) ^ (m - j))) • Φ j := by
  induction m generalizing Φ with
  | zero => simp [binMean]
  | succ m ih =>
    rw [binMean_succ, ih, ih, sum_range_succ' _ (m + 1)]
    have e1 : ∑ j ∈ range (m + 1), ((m.choose j : ℝ) * (q ^ j * (1 - q) ^ (m - j))) • Φ j =
        ∑ j ∈ range (m + 1), ((m.choose (j + 1) : ℝ) * (q ^ (j + 1) * (1 - q) ^ (m - (j + 1)))) •
          Φ (j + 1) + ((1 - q) ^ m) • Φ 0 := by
      rw [sum_range_succ', sum_range_succ _ m]; simp
    rw [e1, smul_add, smul_sum, smul_sum, add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
      push_cast
      rcases (Nat.lt_succ_iff.1 (mem_range.1 hj)).eq_or_lt with h | h
      · subst h; simp; ring
      · have : m - j = (m - (j + 1)) + 1 := by omega
        rw [this, pow_succ (1 - q), pow_succ q]; ring
    · rw [smul_smul]; simp [pow_succ']

theorem binMean_mono (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) {f g : ℕ → ℝ} (h : ∀ j ≤ m, f j ≤ g j) :
    binMean q m f ≤ binMean q m g := by
  induction m generalizing f g with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    have a := mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) (sub_nonneg.2 h1)
    have b := mul_le_mul_of_nonneg_left (ih fun j hj => h (j + 1) (by omega)) h0
    simp only [binMean_succ, smul_eq_mul]; linarith

theorem norm_binMean_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (Φ : ℕ → E) :
    ‖binMean q m Φ‖ ≤ binMean q m fun j => ‖Φ j‖ := by
  induction m generalizing Φ with
  | zero => exact le_rfl
  | succ m ih =>
    rw [binMean_succ, binMean_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (ih _) h0)

/-! ### Moments -/

/-- A successful trial, chosen at random. -/
theorem bin_size (q : ℝ) (m : ℕ) (Φ : ℕ → E) : binMean q (m + 1) (fun j => (j : ℝ) • Φ j) =
    (((m : ℝ) + 1) * q) • binMean q m fun j => Φ (j + 1) := by
  induction m generalizing Φ with
  | zero => simp [binMean]
  | succ m ih =>
    have e : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) • Φ (j + 1)) =
        fun j : ℕ => (j : ℝ) • Φ (j + 1) + Φ (j + 1) := by
      funext j; push_cast; module
    rw [binMean_succ, ih, e, binMean_add, ih, binMean_succ q m fun j => Φ (j + 1)]
    push_cast; module

theorem bin_mean (q : ℝ) (m : ℕ) : binMean q m (fun j => (j : ℝ)) = m * q := by
  cases m with
  | zero => simp [binMean]
  | succ m =>
    have h := bin_size q m fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one, binMean_const] at h
    rw [h]; push_cast; ring

/-- The variance. -/
theorem bin_var (q : ℝ) (m : ℕ) :
    binMean q m (fun j => ((j : ℝ) - m * q) ^ 2) = m * q * (1 - q) := by
  have e : (fun j : ℕ => ((j : ℝ) - m * q) ^ 2) =
      fun j : ℕ => ((j : ℝ) • (j : ℝ) + (-(2 * m * q)) • (j : ℝ)) + (m * q) ^ 2 := by
    funext j; simp only [smul_eq_mul]; ring
  rw [e, binMean_add, binMean_add, binMean_smul, bin_mean, binMean_const]
  cases m with
  | zero => simp [binMean]
  | succ m =>
    have h2 : binMean q m (fun j : ℕ => (((j + 1 : ℕ)) : ℝ)) = m * q + 1 := by
      have : (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) = fun j : ℕ => (j : ℝ) + 1 := by funext j; push_cast; rfl
      rw [this, binMean_add, bin_mean, binMean_const]
    rw [bin_size q m fun j => (j : ℝ), h2]
    simp only [smul_eq_mul]; push_cast; ring

/-- The fourth central moment is at most `m²`. -/
theorem bin_fourth (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) :
    binMean q m (fun j => ((j : ℝ) - m * q) ^ 4) ≤ (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp [binMean]
  | succ m ih =>
    have e1 : (fun j : ℕ => ((j : ℝ) - (m + 1 : ℕ) * q) ^ 4) = fun j : ℕ => ((j : ℝ) - m * q) ^ 4 +
        ((-4 * q) • ((j : ℝ) - m * q) ^ 3 + ((6 * q ^ 2) • ((j : ℝ) - m * q) ^ 2 +
          ((-4 * q ^ 3) • ((j : ℝ) - m * q) + q ^ 4))) := by
      funext j; simp only [smul_eq_mul]; push_cast; ring
    have e2 : (fun j : ℕ => (((j + 1 : ℕ) : ℝ) - (m + 1 : ℕ) * q) ^ 4) =
        fun j : ℕ => ((j : ℝ) - m * q) ^ 4 +
        ((4 * (1 - q)) • ((j : ℝ) - m * q) ^ 3 + ((6 * (1 - q) ^ 2) • ((j : ℝ) - m * q) ^ 2 +
          ((4 * (1 - q) ^ 3) • ((j : ℝ) - m * q) + (1 - q) ^ 4))) := by
      funext j; simp only [smul_eq_mul]; push_cast; ring
    have h3 : binMean q m (fun j : ℕ => (j : ℝ) - m * q) = 0 := by
      rw [binMean_sub, bin_mean, binMean_const, sub_self]
    rw [binMean_succ, e1, e2]
    simp only [binMean_add, binMean_smul, binMean_const, bin_var, h3]
    simp only [smul_eq_mul]
    have h4 : 0 ≤ q * (1 - q) := mul_nonneg h0 (sub_nonneg.2 h1)
    have h5 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have h6 : (m : ℝ) * (q * (1 - q)) ^ 2 ≤ m * (1 / 4) ^ 2 := by gcongr
    have h7 : (1 - q) * q ^ 4 + q * (1 - q) ^ 4 ≤ 1 := by
      have : (1 - q) * q ^ 4 + q * (1 - q) ^ 4 = q * (1 - q) * (1 - 3 * (q * (1 - q))) := by ring
      rw [this]; nlinarith
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- The mean absolute deviation. -/
theorem bin_abs (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) :
    binMean q m (fun j => |(j : ℝ) - m * q|) ≤ √(m * q * (1 - q)) := by
  set v := (m : ℝ) * q * (1 - q)
  have hv : 0 ≤ v := by have := sub_nonneg.2 h1; positivity
  have key (c : ℝ) (hc : 0 < c) : binMean q m (fun j => |(j : ℝ) - m * q|) ≤ (c + v / c) / 2 := by
    have h : binMean q m (fun j : ℕ => (1 / (2 * c)) • ((j : ℝ) - m * q) ^ 2 + c / 2) =
        (c + v / c) / 2 := by
      rw [binMean_add, binMean_smul, bin_var, binMean_const, smul_eq_mul]
      field_simp; ring
    rw [← h]
    refine binMean_mono h0 h1 m fun j _ => ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) two_ne_zero,
      le_div_iff₀ (by positivity), ← sq_abs]
    nlinarith [mul_nonneg hc.le (sq_nonneg (|(j : ℝ) - m * q| - c))]
  rcases hv.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (2 * ε) (by positivity)
    rw [← h, zero_div] at this; linarith
  · refine (key _ (Real.sqrt_pos.2 h)).trans_eq ?_
    rw [Real.div_sqrt]; ring

/-! ### One more trial -/

/-- **One more trial.** -/
theorem bin_step (h0 : 0 < q) (h1 : q < 1) (m : ℕ) {Φ : ℕ → E} (hΦ : ∀ j, ‖Φ j‖ ≤ 1) :
    ‖binMean q (m + 1) Φ - binMean q m Φ‖ ≤ √(q / (1 - q)) * (1 / √((m : ℝ) + 1)) := by
  have hq := sub_pos.2 h1
  set v := ((m : ℝ) + 1) * q * (1 - q)
  have hv : 0 < v := by positivity
  have e : v • (binMean q (m + 1) Φ - binMean q m Φ) =
      q • binMean q (m + 1) fun j => ((j : ℝ) - (m + 1 : ℕ) * q) • Φ j := by
    have a : binMean q (m + 1) (fun j => ((j : ℝ) - (m + 1 : ℕ) * q) • Φ j) =
        binMean q (m + 1) (fun j => (j : ℝ) • Φ j) -
          (((m + 1 : ℕ) : ℝ) * q) • binMean q (m + 1) Φ := by
      rw [← binMean_smul, ← binMean_sub]; congr 1; funext j; module
    rw [a, bin_size, binMean_succ]; push_cast; module
  have b : ‖binMean q (m + 1) fun j => ((j : ℝ) - (m + 1 : ℕ) * q) • Φ j‖ ≤ √v := by
    refine (norm_binMean_le h0.le h1.le _ _).trans ?_
    refine (binMean_mono h0.le h1.le _ (g := fun j => |(j : ℝ) - (m + 1 : ℕ) * q|)
      fun j _ => ?_).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hΦ j)
    · refine (bin_abs h0.le h1.le _).trans_eq ?_
      push_cast; rfl
  have c := congrArg norm e
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hv.le, Real.norm_of_nonneg h0.le] at c
  have d : ‖binMean q (m + 1) Φ - binMean q m Φ‖ ≤ q / √v := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hv)]
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hv)
    calc _ = v * ‖binMean q (m + 1) Φ - binMean q m Φ‖ := by
          rw [mul_assoc, Real.mul_self_sqrt hv.le, mul_comm]
      _ ≤ _ := by rw [c]; gcongr
  refine d.trans_eq ?_
  have e1 : √v = √((m : ℝ) + 1) * √q * √(1 - q) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  have e2 := Real.mul_self_sqrt h0.le
  have := Real.sqrt_pos.2 h0
  have := Real.sqrt_pos.2 hq
  rw [e1, Real.sqrt_div h0.le]
  field_simp
  linarith

/-- **Different numbers of trials.** -/
theorem bin_steps (h0 : 0 < q) (h1 : q < 1) {m n : ℕ} (hm : 0 < m) {Φ : ℕ → E}
    (hΦ : ∀ j, ‖Φ j‖ ≤ 1) : ‖binMean q n Φ - binMean q m Φ‖ ≤
      2 * √(q / (1 - q)) * (|(n : ℝ) - m| / √m) := by
  have key {a b : ℕ} (h : a ≤ b) : ‖binMean q b Φ - binMean q a Φ‖ ≤
      2 * √(q / (1 - q)) * (√b - √a) := by
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      have h2 := bin_step h0 h1 b hΦ
      have h3 : 1 / √((b : ℝ) + 1) ≤ 2 * (√((b : ℝ) + 1) - √b) := by
        have h1 : 0 < √((b : ℝ) + 1) := by positivity
        have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) b)
        have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ b + 1 by positivity)
        rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (√((b : ℝ) + 1) - √b)]
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (q / (1 - q)))
      have h5 := norm_add_le (binMean q (b + 1) Φ - binMean q b Φ) (binMean q b Φ - binMean q a Φ)
      rw [sub_add_sub_cancel] at h5
      push_cast; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have h2 : |√(n : ℝ) - √m| ≤ |(n : ℝ) - m| / √m := by
    rw [le_div_iff₀ hs]
    have e : (n : ℝ) - m = (√(n : ℝ) - √m) * (√n + √m) := by
      have a := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have b := Real.mul_self_sqrt hm'.le
      linear_combination b - a
    have h3 := Real.sqrt_nonneg (n : ℝ)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < √(n : ℝ) + √m)]
    gcongr; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rcases le_total m n with h | h
  · refine (key h).trans ?_
    gcongr; exact le_abs_self _
  · rw [norm_sub_rev, abs_sub_comm]
    refine (key h).trans ?_
    gcongr; exact le_abs_self _

/-- **A binomial number of trials.** -/
theorem bin_thin (p q : ℝ) (n : ℕ) (Φ : ℕ → E) :
    binMean p n (fun m => binMean q m Φ) = binMean (p * q) n Φ := by
  induction n generalizing Φ with
  | zero => rfl
  | succ n ih =>
    have e : (fun m => binMean q (m + 1) Φ) = fun m => (1 - q) • binMean q m Φ +
        q • binMean q m fun j => Φ (j + 1) := rfl
    rw [binMean_succ, e, binMean_add, binMean_smul, binMean_smul, ih, ih, binMean_succ]
    module

/-- **Only the mean matters** if the chance `q` is small. -/
theorem bin_compare (h0 : 0 < q) (h1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m n : ℕ} (hm : 0 < m)
    {Φ : ℕ → E} (hΦ : ∀ j, ‖Φ j‖ ≤ 1) : ‖binMean q m Φ - binMean (p * q) n Φ‖ ≤
      2 * √(q / (1 - q)) * ((|(m : ℝ) - n * p| + √n) / √m) := by
  have hm' : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have e : binMean q m Φ - binMean (p * q) n Φ =
      binMean p n fun i => binMean q m Φ - binMean q i Φ := by
    rw [binMean_sub, binMean_const, bin_thin]
  rw [e]
  refine (norm_binMean_le hp0 hp1 _ _).trans ?_
  have h2 : ∀ i ≤ n, ‖binMean q m Φ - binMean q i Φ‖ ≤ (2 * √(q / (1 - q)) / √m) •
      (|(i : ℝ) - n * p| + |(m : ℝ) - n * p|) := fun i _ => by
    rw [norm_sub_rev]
    refine (bin_steps h0 h1 hm hΦ).trans ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    calc |(i : ℝ) - m| = |((i : ℝ) - n * p) - (m - n * p)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  refine (binMean_mono hp0 hp1 _ h2).trans ?_
  rw [binMean_smul, binMean_add, binMean_const, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  rw [add_comm]
  gcongr
  refine (bin_abs hp0 hp1 _).trans (Real.sqrt_le_sqrt ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := sub_nonneg.2 hp1
  calc (n : ℝ) * p * (1 - p) ≤ n * 1 * 1 := by gcongr; linarith
    _ = n := by ring

end TwoNormal
