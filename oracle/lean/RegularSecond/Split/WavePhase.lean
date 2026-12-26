module
public import RegularSecond.Split.WaveBound

/-! # The two envelopes have complementary phases

The first center is 2 and the second is 3+z/N, where z is 0 or 1/2.
At inverse width N+z both cosines start at peaks, up to O(1/N).
At the other phase the two squared cosines add to one, up to O(κ). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Wave
open LineValues
variable {ψ ψ' : ℝ → ℝ} {N : ℕ} {R h a ω b β I V W D ε κ T : ℝ}

variable {rev : Bool}

/-- Near a multiple of π, almost the entire energy survives. -/
private theorem peak (H : Bdd ψ ψ' R) (hR : R ≤ 1/32) (hω : |ω| ≤ 2)
    (j : ℤ) (hb : |b + j*π| ≤ 1/8) :
    15/16 * (∫ x, ψ x ^ 2) ≤ J ψ ω b := by
  rw [← integral_const_mul]
  refine integral_mono (H.square.i.const_mul _) (bdd H ω b).square.i fun x => ?_
  by_cases hx : R < |x|
  · simp [env,H.z x hx]
  have ht : |ω*x+b+j*π| ≤ 1/4 := by
    rw [add_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hh : |ω| * |x| ≤ 2 * (1/32) :=
      mul_le_mul hω ((not_lt.mp hx).trans hR) (abs_nonneg _) (by norm_num)
    linarith
  have hs : sin (ω*x+b+j*π)^2 ≤ (1/4:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs.trans ht) 2
  have hs' : ((-1:ℝ)^j)^2 = 1 := by rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]; norm_num
  rw [sin_add_int_mul_pi,mul_pow,hs',one_mul] at hs
  have hc : 15/16 ≤ cos (ω*x+b)^2 := by linarith [sin_sq_add_cos_sq (ω*x+b)]
  rw [env,mul_pow,mul_comm (15/16:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

private theorem complement (H : Bdd ψ ψ' R) {c : ℝ} (j : ℤ)
    (hc : |c - (b - π/2 - j*π)| ≤ 8*κ) :
    |J ψ ω b + J ψ ω c - ∫ x, ψ x ^ 2| ≤ 16*κ*(∫ x, ψ x ^ 2) := by
  have hi := (bdd H ω b).square.i
  have hj := (bdd H ω c).square.i
  have hk := H.square.i
  have hs : ((-1:ℝ)^j)^2 = 1 := by rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]; norm_num
  rw [J,J,← integral_add hi hj,← integral_sub (f := fun x => env ψ ω b x^2 + env ψ ω c x^2) (hi.add hj) hk,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hi.add hj).sub hk).abs (hk.const_mul _) fun x => ?_)
  let u := ω*x + b
  let v := ω*x + c
  let t := u - π/2 - j*π
  have hv : |cos v - cos t| ≤ 8*κ := by
    refine (abs_cos_sub_cos_le v t).trans ?_
    rw [show v - t = c - (b - π/2 - j*π) by unfold v t u; ring]; exact hc
  have ha : |cos v + cos t| ≤ 2 := (abs_add_le _ _).trans
    (by linarith [abs_cos_le_one v,abs_cos_le_one t])
  have ht : cos t ^ 2 = sin u ^ 2 := by
    unfold t; rw [cos_sub_int_mul_pi,cos_sub_pi_div_two,mul_pow,hs,one_mul]
  have h : cos u ^ 2 + cos t ^ 2 = 1 := by rw [ht,add_comm,sin_sq_add_cos_sq]
  have he : env ψ ω b x ^ 2 + env ψ ω c x ^ 2 - ψ x ^ 2 =
      ((cos v - cos t)*(cos v + cos t)) * ψ x ^ 2 := by
    rw [env,env]
    change (ψ x * cos u)^2 + (ψ x * cos v)^2 - ψ x^2 = _
    linear_combination ψ x^2 * h
  dsimp only
  rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (ψ x))]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul hv ha (abs_nonneg _)
    ((abs_nonneg _).trans hv)).trans_eq (by ring)) (sq_nonneg _)

def center (rev : Bool) (N : ℕ) := 3 + offset rev / N

theorem z_mem (rev : Bool) : offset rev ∈ Icc (0:ℝ) (1/2) := by
  cases rev <;> norm_num [offset]

private theorem z_err (rev : Bool) (hN : 0 < N) (hb : band N κ h) :
    |(1/h) * (offset rev / N) - offset rev| ≤ κ := by
  have hN' : (0:ℝ) < N := by positivity
  rw [show (1/h) * (offset rev / N) - offset rev = (1/h - N) * offset rev / N
    by field_simp,abs_div,abs_mul,abs_of_pos hN',abs_of_nonneg (z_mem rev).1]
  rw [div_le_iff₀ hN']
  exact (mul_le_of_le_one_right (abs_nonneg _) ((z_mem rev).2.trans (by norm_num))).trans hb

theorem pair_cancel (H : Bdd ψ ψ' R) (hN : 0 < N) (hb : band N κ h)
    (hp : phase (offset (!rev)) κ h) :
    |J ψ (freq N h) (arg h (0-2)) + J ψ (freq N h) (arg h (0-center rev N)) -
      ∫ x, ψ x ^ 2| ≤ 16*κ*(∫ x, ψ x ^ 2) := by
  obtain ⟨m,hm⟩ := hp
  have hz : offset (!rev) + offset rev = 1/2 := by cases rev <;> norm_num [offset]
  have h1 := z_err rev hN hb
  have h2 := abs_add_le (1/h - (m+offset (!rev))) ((1/h)*(offset rev/N) - offset rev)
  have h3 : |(1/h - (m+offset (!rev))) + ((1/h)*(offset rev/N) - offset rev)| ≤ 2*κ := by
    linarith
  refine complement H (m:ℤ) ?_
  rw [show arg h (0-center rev N) - (arg h (0-2) - π/2 - (m:ℤ)*π) =
    -(π*((1/h - (m+offset (!rev))) + ((1/h)*(offset rev/N) - offset rev))) by
      unfold arg center; push_cast; linear_combination -π*hz,
    abs_neg,abs_mul,abs_of_pos pi_pos]
  exact (mul_le_mul pi_lt_four.le h3 (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem pair_peak (H : Bdd ψ ψ' R) (hR : R ≤ 1/32) (hN : 0 < N)
    (hκ : κ ≤ 1/32) (hb : band N κ h) (hμ : 1/h = (N:ℝ) + offset rev) :
    15/16 * (∫ x, ψ x ^ 2) ≤ J ψ (freq N h) (arg h (0-2)) ∧
    15/16 * (∫ x, ψ x ^ 2) ≤ J ψ (freq N h) (arg h (0-center rev N)) := by
  have hω : |freq N h| ≤ 2 := by
    rw [freq,hμ,sub_add_cancel_left,abs_mul,abs_neg,abs_of_pos pi_pos,abs_of_nonneg (z_mem rev).1]
    exact (mul_le_mul pi_lt_four.le (z_mem rev).2 (z_mem rev).1 (by norm_num)).trans_eq
      (by norm_num)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, (k:ℝ) = 2*offset rev := by
    cases rev
    · exact ⟨1,by norm_num [offset]⟩
    · exact ⟨0,by norm_num [offset]⟩
  constructor
  · refine peak H hR hω (2*N+k) ?_
    rw [arg,hμ]; push_cast
    rw [hk,show π*((N:ℝ)+offset rev)*(0-2) + (2*N+2*offset rev)*π = 0 by ring]
    norm_num
  · refine peak H hR hω (3*N+2*k) ?_
    push_cast
    rw [hk,show arg h (0-center rev N) + (3*(N:ℝ)+2*(2*offset rev))*π =
      -(π*((1/h)*(offset rev/N) - offset rev)) by unfold arg center; rw [hμ]; ring,
      abs_neg,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul pi_lt_four.le ((z_err rev hN hb).trans hκ) (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)

end OracleCount.RegularSecond.Split.Wave
