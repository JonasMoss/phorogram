module
public import RegularSecond.AIC.LogScale

/-! # Operator bound for the tilted likelihood matrices
See oracle/notes/regular-ranking.md section 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

theorem mat_op (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (n : ℕ) : OpBound (mat f n M m) (1/(2*n:ℝ)) := by
  let p := fun i : Fin M => pr f M i
  let q := fun i : Fin M => pr f m (block M m i)
  let H := fun i j : Fin M => hit M m i j
  have hq (i : Fin M) : 0 < q i := lt_of_lt_of_le (by positivity : 0 < c/m)
    (pr_lower hf hb hm (mem_range.mpr (block_lt hm hM hd i.isLt)))
  have hp (i) : 0 ≤ p i := hf.pr_nonneg _ _
  refine ⟨by positivity,fun w => ?_⟩
  have row (i : Fin M) :
      (∑ j, mat f n M m i j * w j)^2 ≤
        (1/(2*n:ℝ))^2 * ∑ j, H j i * p i / q j * w j^2 := by
    let a := fun j => H i j * √(p j)
    let b := fun j => H i j * w j
    have e (j) : H i j ^ 2 = H i j := by unfold H hit; split <;> norm_num
    have v : (∑ j, a j ^ 2) = q i := by
      simp only [a,mul_pow,e,sq_sqrt (hp _)]
      exact row_mass hf hm hM hd i
    have g : ∑ j, mat f n M m i j * w j =
        √(p i) / (2*n*q i) * ∑ j, a j*b j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change H i j * √(p i) * √(p j) / (2*n*q i) * w j = _
      unfold a b
      rw [mul_mul_mul_comm (H i j) _ (H i j),← sq,e]
      ring
    have y : ∑ j, H j i * p i / q j * w j^2 = p i / q i * ∑ j, b j ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [b,H,hit,q]
      by_cases h : block M m i = block M m j
      · simp [h]
      simp [h,Ne.symm h]
    rw [g,mul_pow,y]
    have t := sum_mul_sq_le_sq_mul_sq univ a b
    rw [v] at t
    refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq ?_
    rw [div_pow,sq_sqrt (hp i)]
    have := hq i
    field_simp
  refine (sum_le_sum fun i _ => row i).trans_eq ?_
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← sum_div]
  have e : ∑ j, H i j * p j = q i := row_mass hf hm hM hd i
  rw [e,div_self (hq i).ne',one_mul]

theorem tilt_op (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (n : ℕ) (t : ℝ) :
    OpBound (tiltMat f n M m t) (|1+t|/(2*n:ℝ)) := by
  simpa only [tiltMat,abs_neg,mul_one_div] using
    Maxima.opBound_smul (mat_op hf hc hb hm hM hd n) (-(1+t))

end OracleCount.RegularSecond.AIC.LogScore
