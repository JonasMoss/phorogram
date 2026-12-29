module
public import Count.Envelope
import Mathlib.Tactic

/-! # Eliminating the deterministic visit budget from the count tail

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Sum the tail
bound for budget s along the line d = 5s + ⌈2 log N⌉ + k + 1.
This gives a uniform exponential remainder after subtracting five
times the actual visit bound and a logarithmic allowance.
-/

open MeasureTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N C : ℝ} {Y V : Ω → ℝ}

private theorem count_tail_slice (hC : 0 ≤ C) (hN : 1 ≤ N) (s k : ℕ) :
    let d := 5*s+⌈2*log N⌉₊+k+1
    C*N^2*(√N*exp (log 16 * ((2*s:ℕ):ℝ)-2*d)) ≤
      (C * exp (-((k:ℝ)+1))) * (1/2:ℝ)^s := by
  intro d
  have hn := zero_lt_one.trans_le hN
  have hs : √N ≤ N := by
    rw [sqrt_le_left hn.le]
    nlinarith
  have hl : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have h₁ : N^2*N = exp ((↑(3:ℕ):ℝ)*log N) := by
    rw [exp_natCast_mul,exp_log hn]
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
    (by positivity : 0 ≤ C*N^2)).trans ?_
  rw [show C*N^2*(N*exp (log 16 * ((2*s:ℕ):ℝ)-2*d)) =
    C*((N^2*N)*exp (log 16 * ((2*s:ℕ):ℝ)-2*d)) by ring, h₁,← exp_add,mul_assoc C]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he s) (exp_pos _).le)) hC
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  unfold d
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg s),Nat.le_ceil (2*log N),
    log_nonneg hN,Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) k]

theorem visit_count_remainder (hC : 0 ≤ C) (hN : 1 ≤ N) (hv : ∀ x, 0 ≤ V x)
    (ht : ∀ s d : ℕ, μ.real {x | Y x > (d:ℝ)+1 ∧ V x ≤ s} ≤
      C*N^2*(√N*exp (log 16 * ((2*s:ℕ):ℝ)-2*d))) (k : ℕ) :
    μ.real {x | Y x > 5*V x+2*log N+8+k} ≤ 2*C * exp (-((k:ℝ)+1)) := by
  let d (s : ℕ) := 5*s+⌈2*log N⌉₊+k+1
  let E (s : ℕ) := {x | Y x > (d s:ℝ)+1 ∧ V x ≤ s}
  have hsub : {x | Y x > 5*V x+2*log N+8+k} ⊆ ⋃ s, E s := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌈V x⌉₊,?_,Nat.le_ceil _⟩
    change Y x > 5*V x+2*log N+8+k at hx
    unfold d
    push_cast
    linarith only [hx,Nat.ceil_lt_add_one (hv x),
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg hN) : 0 ≤ 2*log N)]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (C * exp (-((k:ℝ)+1)))
  have he : ∑' s : ℕ, (C * exp (-((k:ℝ)+1))) * (1/2:ℝ)^s =
      2*C * exp (-((k:ℝ)+1)) := by rw [hs.tsum_eq]; ring
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [← he,ENNReal.ofReal_tsum_of_nonneg (fun s => by positivity) hs.summable]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun s => ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (E s)) (by positivity)).mpr
    ((ht s (d s)).trans (count_tail_slice hC hN s k))

end OracleCount.GridCone
