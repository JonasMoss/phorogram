module
public import RegularSecond.AIC.LogLocal

/-! # Bounds including samples with empty cells
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c : ℝ}

private theorem average {u v : ℕ → ℝ} (hu : ∀ j ∈ range m, 0 ≤ u j)
    (hs : ∑ j ∈ range m, u j = 1) (hv : ∀ j ∈ range m, |log (m*v j)| ≤ n) :
    |-empirical m u v| ≤ n := by
  rw [abs_neg,empirical]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ j ∈ range m, u j * n) (sum_le_sum fun j hj => ?_) ?_)
  · rw [abs_mul,abs_of_nonneg (hu j hj)]
    exact mul_le_mul_of_nonneg_left (hv j hj) (hu j hj)
  · rw [← sum_mul,hs,one_mul]

theorem global_scores (hf : UnitH1 f f') (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hm : 0 < m) (hl : m ≤ n) (hc : 1/(n:ℝ) ≤ c)
    {X : Fin n → ℝ} (hx : Inside X) :
    |test f m X - base f m - quadratic f m X| ≤ 3*(n:ℝ)^3 ∧
    ∀ b : Bool, |linear f m X - train b m X - quadratic f m X| ≤ 3*(n:ℝ)^3 := by
  have hn := hm.trans_le hl
  have M : (1:ℝ) ≤ m := by exact_mod_cast hm
  have L : (m:ℝ) ≤ n := by exact_mod_cast hl
  have N := M.trans L
  let u := masses (data m X)
  let p := pr f m
  have U := normalized hm hn hx
  have P := hf.sum_pr hm
  have up (j) (hj : j ∈ range m) : 0 ≤ u j := by
    simp only [u,masses,dite_eq_left (mem_range.mp hj)]; positivity
  have pp (j) (_ : j ∈ range m) : 0 ≤ p j := hf.pr_nonneg _ _
  have ub (j) (hj : j ∈ range m) : u j ≤ 1 := (single_le_sum up hj).trans_eq U
  have pb (j) (hj : j ∈ range m) : p j ≤ 1 := (single_le_sum pp hj).trans_eq P
  have low (j) (hj : j ∈ range m) : 1/(n:ℝ) ≤ m*p j :=
    hc.trans (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (pr_lower hf hb hm hj))
  have lg {x : ℝ} (a : 1/(n:ℝ) ≤ m*x) (b : x ≤ 1) : |log (m*x)| ≤ n := by
    have e := log_le_log (by positivity) a
    rw [log_div one_ne_zero (by positivity),log_one] at e
    exact abs_le.mpr ⟨by linarith [log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))],
      by linarith [log_le_sub_one_of_pos (lt_of_lt_of_le (by positivity) a),
        mul_le_of_le_one_right (by positivity : 0 ≤ (m:ℝ)) b]⟩
  have raw (j) (hj : j ∈ range m) (h : u j ≠ 0) : |log (m*u j)| ≤ n := by
    apply lg _ (ub j hj)
    refine le_trans ?_ (le_mul_of_one_le_left (up j hj) M)
    simp only [u,masses,dite_eq_left (mem_range.mp hj)] at h ⊢
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show (data m X ⟨j,_⟩).val ≠ 0 from
      fun e => h (by rw [e]; simp))
  have ev (j) (hj : j ∈ range m) : |log (m*evaluated n m u j)| ≤ n := by
    unfold evaluated
    split
    · have a : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr N)
      apply lg
      · rw [mixed,mul_add,show (m:ℝ)*(1/(n*m:ℝ)) = 1/n by field_simp]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg a (up j hj)))
      · unfold mixed
        have e : 1/(n*m:ℝ) ≤ 1/n := by
          apply one_div_le_one_div_of_le (by positivity)
          exact le_mul_of_one_le_right (by positivity) M
        linarith [mul_le_of_le_one_right a (ub j hj)]
    · next h => exact raw j hj fun z => h ⟨j,hj,z⟩
  have pl (j) (hj : j ∈ range m) := lg (low j hj) (pb j hj)
  have q : |quadratic f m X| ≤ (n:ℝ)^3 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans
      (b := ∑ _j ∈ range m, (n:ℝ)^2) (sum_le_sum fun j hj => ?_) ?_)
    · have e := (div_le_iff₀ (by positivity)).mp (low j hj)
      have a := pp j hj
      have d : 0 < p j := lt_of_le_of_ne a (by intro h; rw [← h] at e; norm_num at e)
      change |pearson (p j) (u j)| ≤ _
      rw [pearson,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      have t : |u j - p j| ≤ 1 := abs_le.mpr
        ⟨by linarith [pb j hj,up j hj],by linarith [ub j hj]⟩
      nlinarith only [e, mul_le_mul_of_nonneg_right L (mul_nonneg a (Nat.cast_nonneg n)),
        sq_abs (u j-p j),pow_le_pow_left₀ (abs_nonneg _) t 2]
    · rw [sum_const,card_range,nsmul_eq_mul,pow_succ _ 2, mul_comm]
      gcongr
  have finish (x y : ℝ) (a : |x| ≤ n) (b : |y| ≤ n) :
      |x-y-quadratic f m X| ≤ 3*(n:ℝ)^3 := by
    have e : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ N (by decide)
    exact (abs_sub _ _).trans (by linarith [abs_sub x y])
  refine ⟨finish _ _ (average pp P ev) (average pp P pl),fun b =>
    finish _ _ (average up U pl) ?_⟩
  cases b
  · apply average up U
    intro j hj
    by_cases z : u j = 0
    · change |log (m*u j)| ≤ _
      simp [z]
    exact raw j hj z
  · exact average up U ev

end OracleCount.RegularSecond.AIC.LogScore
