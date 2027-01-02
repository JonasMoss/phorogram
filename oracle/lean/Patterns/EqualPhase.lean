module
public import Patterns.EqualCost
import Mathlib.Tactic

/-! # Passing equal splits to a fixed phase

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {P : ℝ → ℝ} {h : ℝ}

theorem two_le (Q : Pattern) : (2:ℝ) ≤ Q.k := by exact_mod_cast Q.two

theorem logk_pos (Q : Pattern) : 0 < log Q.k := log_pos (by linarith [two_le Q])

theorem period (hu : Uniform Q) (hp : Profile (base Q) P) :
    Function.Periodic P (log Q.k) := by
  refine hp.periods _ (AddSubgroup.subset_closure ⟨(),⟨0,Q.kpos⟩,?_⟩)
  simp only [base]
  rw [hu,one_div,Real.log_inv,neg_neg]

theorem phase_limit (hu : Uniform Q) (hp : Profile (base Q) P) (hh : 0 < h) :
    Tendsto (fun n : ℕ => cost Q (h*Q.k^n)/(h*Q.k^n)) atTop (𝓝 (P (log h))) := by
  have ht := tendsto_atTop_add_const_left atTop (log h)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (logk_pos Q))
  have hl := (Window.mean_of_profile hp).limit.comp ht
  change Tendsto (fun n : ℕ => Window.average (base Q) (log h + n * log Q.k) -
    P (log h + n * log Q.k)) atTop (𝓝 0) at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert hl.norm using 1
  · ext n
    have hk := kpos Q
    rw [Window.average_eq,Window.mean_eq_risk _ (exp_pos _),log_exp,
      (period hu hp).nat_mul n (log h)]
    unfold cost value
    rw [integral_const_mul,mul_div_cancel_left₀ _ (by positivity),
      log_mul hh.ne' (by positivity),Real.log_pow]
    rfl
  · simp

def margin (Q : Pattern) : ℝ := 1/20 / (Q.k - (1:ℝ))

theorem margin_le (Q : Pattern) : margin Q ≤ 1/20 := by
  have hk := two_le Q
  rw [margin,div_le_iff₀ (by linarith)]
  linarith

theorem tail (Q : Pattern) (hb : Q.k ≤ B h) :
    excess Q (price Q (h*Q.k)) ≤ ((Q.k:ℝ)-1) * margin Q := by
  have hk := two_le Q
  have hc : 6 * ((Q.k:ℝ)-1) ≤ (Q.k:ℝ)^3 - Q.k := by
    nlinarith [mul_nonneg (show 0 ≤ (Q.k:ℝ)-2 by linarith)
      (show 0 ≤ (Q.k:ℝ)^2+2*Q.k-3 by nlinarith)]
  have he : price Q (h*Q.k) = B h * ((Q.k:ℝ)^3 - Q.k) := by
    rw [price,mul_div_cancel_right₀ _ (kpos Q).ne',B,B]
    ring
  have hb' : 2 * (6 * ((Q.k:ℝ)-1)) ≤ price Q (h*Q.k) := by
    rw [he]
    exact mul_le_mul (hk.trans hb) hc (by linarith) ((kpos Q).le.trans hb)
  rw [margin,mul_div_cancel₀ _ (by linarith : (Q.k:ℝ)-1 ≠ 0)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(price Q (h*Q.k) - (Q.k-1) + 0) by linarith)
  linarith only [hb',hk,excess_bound Q (price Q (h*Q.k)) 0]

theorem phase_upper (hu : Uniform Q) (hp : Profile (base Q) P) (hh : 0 < h) :
    P (log h) ≤ cost Q h / h := by
  have hk := kpos Q
  apply le_of_tendsto (phase_limit hu hp hh)
  refine Eventually.of_forall fun n => ?_
  rw [div_le_div_iff₀ (by positivity) hh, mul_comm (cost Q _), mul_left_comm (cost Q h)]
  apply mul_le_mul_of_nonneg_left _ hh.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    have e := step_upper hu (mul_pos (mul_pos hh (pow_pos hk n)) hk)
    rw [mul_div_cancel_right₀ _ hk.ne'] at e
    exact e.trans ((mul_le_mul_of_nonneg_left ih hk.le).trans_eq (by ring))

theorem phase_lower_of (hu : Uniform Q) (hp : Profile (base Q) P) (hh : 0 < h)
    {δ : ℝ} (hm : 0 ≤ δ) (hb : Q.k ≤ B h)
    (ht : ∀ t : ℝ, Q.k ≤ B t → excess Q (price Q (t*Q.k)) ≤ ((Q.k:ℝ)-1)*δ) :
    (cost Q h - δ) / h ≤ P (log h) := by
  have hk := kpos Q
  have h1 : 1 ≤ (Q.k:ℝ) := by linarith [two_le Q]
  have e (n : ℕ) : (cost Q h - δ)*Q.k^n ≤ cost Q (h*Q.k^n) - δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← mul_assoc]
      have hb' : Q.k ≤ B (h*Q.k^n) := by
        have hl := le_mul_of_one_le_right hh.le (one_le_pow₀ h1 (n := n))
        exact hb.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.le hl 3) (by norm_num))
      have hs := step_lower hu (mul_pos (mul_pos hh (pow_pos hk n)) hk)
      rw [mul_div_cancel_right₀ _ hk.ne'] at hs
      linarith only [mul_le_mul_of_nonneg_right ih hk.le,hs,ht _ hb']
  apply ge_of_tendsto (phase_limit hu hp hh)
  refine Eventually.of_forall fun n => ?_
  rw [div_le_div_iff₀ hh (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left ((e n).trans (sub_le_self _ hm)) hh.le]

theorem phase_lower (hu : Uniform Q) (hp : Profile (base Q) P) (hh : 0 < h)
    (hb : Q.k ≤ B h) : (cost Q h - margin Q) / h ≤ P (log h) := by
  refine phase_lower_of hu hp hh ?_ hb (fun _ => tail Q)
  exact div_nonneg (by norm_num) (by linarith [two_le Q])

theorem positive (hu : Uniform Q) (hp : Profile (base Q) P) (x : ℝ) : 0 < P x := by
  have ht := tendsto_atTop_add_const_left atTop x
    (tendsto_natCast_atTop_atTop.atTop_mul_const (logk_pos Q))
  obtain ⟨n,hn⟩ := ((Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop
    (12*(Q.k:ℝ)))).exists
  let h := exp (x + n * log Q.k)
  change 12*(Q.k:ℝ) ≤ h at hn
  have hh : 0 < h := exp_pos _
  have h1 : 1 ≤ h := by linarith [two_le Q]
  have hb : Q.k ≤ B h := by
    unfold B
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2)) hh.le]
  have hl := phase_lower hu hp hh hb
  dsimp [h] at hl
  rw [log_exp,(period hu hp).nat_mul n x] at hl
  exact lt_of_lt_of_le (div_pos (by linarith [noise_lower Q hh, margin_le Q]) hh) hl

#print axioms phase_lower
#print axioms phase_upper
#print axioms positive

end OracleCount.Patterns.Equal
